import Models.Grammar.Ops
import Models.Grammar.Scan
import NN.Spec.Layers.Rnn
import NN.Spec.Layers.Gru
import NN.Spec.Layers.Lstm

/-! # Recurrent networks as grammar terms

A recurrent network unrolled over a sequence of fixed length `T` is a `scan` of its cell with
the same parameters at every step. The cell is itself a term: the Elman RNN cell is
`concat ; linear ; tanh`, so changing its nonlinearity or its affine map is editing one atom.
The GRU and LSTM cells are wired from their gates (`Ops.gruCell`, `Ops.lstmCell`: concatenation,
linear maps, sigmoid and tanh, products, sums), and `gruCell_eval`, `lstmCell_eval` prove that
they compute TorchLean's `gruCellSpec` and `lstmCellSpec`.

| Model | Term | TorchLean reference |
| --- | --- | --- |
| Elman RNN | `rnn` | `Spec.rnnSequenceSpec` |
| GRU | `gru` | `Spec.gruSequenceSpec` |
| LSTM | `lstm` | `Spec.lstmSequenceSpec` |

`eval_recurrent` gives the meaning of any single-state recurrent term; the three model
theorems are its instances. -/

open Spec TorchLean TorchLean.Tensor NN.GraphSpec Activation

namespace OpenTheory.Grammar.Zoo

open Arch Ops

/-- The output pattern of a recurrent layer whose output is its new state: copy the state. -/
def emitState {ps : List Shape} {h d : ℕ} (cell : Arch ps [[h], [d]] [[h]]) :
    Arch ps ([[h]] ++ [[d]]) ([[h]] ++ [[h]]) :=
  post cell (copy [[h]])

/-- Unroll a cell `(h, x) ↦ h'` over `T` steps from the initial state, emitting every state. -/
def recurrent {ps : List Shape} {h d : ℕ} (T : ℕ) (cell : Arch ps [[h], [d]] [[h]]) :
    Arch ps [[h], [T, d]] [[T, h]] :=
  post (scan (S := [[h]]) (x := [d]) (y := [h]) T (emitState cell))
    (par (drop [[h]]) (id [[T, h]]))

section

variable {α : Type} [Scalar α]

/-- A recurrent term emits the states of `Sequence.mapAccum` run with its cell. -/
theorem eval_recurrent {ps : List Shape} {h d : ℕ} (T : ℕ) (cell : Arch ps [[h], [d]] [[h]])
    (p : TensorPack α ps) (F : Tensor α [h] → Tensor α [d] → Tensor α [h])
    (hF : ∀ s x, cell.eval p (.cons s (.cons x .nil)) = .cons (F s x) .nil)
    (h₀ : Tensor α [h]) (xs : Tensor α [T, d]) :
    (recurrent T cell).eval p (.cons h₀ (.cons xs .nil)) =
      .cons (Tensor.dim (Sequence.mapAccum T h₀ fun i prev =>
        let next := F prev (get xs i); (next, next)).2.getScalar) .nil := by
  have hmap := mapAccum_map T (fun s : Tensor α [h] => TensorPack.cons s .nil) h₀
    (fun i prev => let next := F prev (get xs i); (next, next))
    (scanStep ((emitState cell).eval p) xs)
    (by
      intro i s
      simp only [scanStep, emitState, eval_post, TensorPack.append, hF]
      rfl)
  calc (recurrent T cell).eval p (.cons h₀ (.cons xs .nil))
      = (par (drop [[h]]) (id [[T, h]])).eval .nil
          ((scan (S := [[h]]) (x := [d]) (y := [h]) T (emitState cell)).eval p
            ((TensorPack.cons h₀ .nil).append (.cons xs .nil))) := by
        simp only [recurrent, eval_post]
        rfl
    _ = _ := by
      rw [eval_scan, hmap]
      rfl

/-- Parameter ABI of the Elman RNN cell: one matrix on `[x; h]` and a bias. -/
abbrev rnnParams (d h : ℕ) : List Shape := [[h, d + h], [h]]

/-- The Elman RNN cell `(h, x) ↦ tanh(W [x; h] + b)`. -/
def rnnCell (d h : ℕ) : Arch (rnnParams d h) [[h], [d]] [[h]] :=
  seq (swap [[h]] [[d]]) (seq (concatVec d h) (seq (linear (d + h) h)
    (act .tanh [h])))

/-- The Elman RNN unrolled over `T` steps. -/
def rnn (T d h : ℕ) : Arch (rnnParams d h) [[h], [T, d]] [[T, h]] := recurrent T (rnnCell d h)

/-- The RNN term computes TorchLean's `rnnSequenceSpec`, for every initial state. -/
theorem rnn_spec_eq {T d h : ℕ} (m : RNNSpec α d h) (h₀ : Tensor α [h]) (xs : Tensor α [T, d]) :
    (rnn T d h).eval (.cons m.weights (.cons m.bias .nil)) (.cons h₀ (.cons xs .nil)) =
      .cons (rnnSequenceSpec m xs h₀) .nil := by
  rw [rnn, eval_recurrent T (rnnCell d h) (.cons m.weights (.cons m.bias .nil))
    (fun s x => rnnCellSpec m x s) (fun _ _ => rfl)]
  unfold rnnSequenceSpec
  rfl

/-- The GRU unrolled over `T` steps. -/
def gru (T d h : ℕ) : Arch (gruParams d h) [[h], [T, d]] [[T, h]] := recurrent T (gruCell d h)

/-- The parameter pack of a TorchLean GRU. -/
def gruPack {d h : ℕ} (m : GRUSpec α d h) : TensorPack α (gruParams d h) :=
  .cons m.resetWeight (.cons m.resetBias (.cons m.updateWeight (.cons m.updateBias
    (.cons m.candidateWeight (.cons m.candidateBias .nil)))))

/-- The GRU cell term computes TorchLean's `gruCellSpec`. -/
theorem gruCell_eval {d h : ℕ} (m : GRUSpec α d h) (s : Tensor α [h]) (x : Tensor α [d]) :
    (gruCell d h).eval (gruPack m) (.cons s (.cons x .nil)) = .cons (gruCellSpec m x s) .nil := by
  let r := sigmoidSpec (addSpec (matVecMulSpec m.resetWeight (concatAxisSpec .scalar x s))
    m.resetBias)
  let z := sigmoidSpec (addSpec (matVecMulSpec m.updateWeight (concatAxisSpec .scalar x s))
    m.updateBias)
  let n := tanhSpec (addSpec (matVecMulSpec m.candidateWeight
    (concatAxisSpec .scalar x (mulSpec r s))) m.candidateBias)
  have hp : gruPack m = (TensorPack.cons m.resetWeight (.cons m.resetBias (.cons m.updateWeight
      (.cons m.updateBias .nil)))).append (TensorPack.nil.append
        ((TensorPack.cons m.candidateWeight (.cons m.candidateBias .nil)).append .nil)) := rfl
  have hG : (gruGates d h).eval (.cons m.resetWeight (.cons m.resetBias (.cons m.updateWeight
      (.cons m.updateBias .nil)))) (.cons s (.cons x .nil)) =
      .cons s (.cons x (.cons r (.cons z .nil))) := rfl
  have hR : (gruReset d h).eval .nil (.cons s (.cons x (.cons r (.cons z .nil)))) =
      .cons z (.cons s (.cons x (.cons (mulSpec r s) .nil))) := rfl
  have hC : (gruCandidate d h).eval (.cons m.candidateWeight (.cons m.candidateBias .nil))
      (.cons z (.cons s (.cons x (.cons (mulSpec r s) .nil)))) =
      .cons z (.cons s (.cons n .nil)) := rfl
  have hM : (gruMix h).eval .nil (.cons z (.cons s (.cons n .nil))) =
      .cons (addSpec (mulSpec (subSpec (Tensor.full (.dim h .scalar) 1) z) n) (mulSpec z s))
        .nil := rfl
  rw [hp, gruCell, eval_seq_append, hG, eval_seq_append, hR, eval_seq_append, hC, hM]
  rfl

/-- The GRU term computes TorchLean's `gruSequenceSpec`, for every initial state. -/
theorem gru_spec_eq {T d h : ℕ} (m : GRUSpec α d h) (h₀ : Tensor α [h]) (xs : Tensor α [T, d]) :
    (gru T d h).eval (gruPack m) (.cons h₀ (.cons xs .nil)) =
      .cons (gruSequenceSpec m xs h₀) .nil := by
  rw [gru, eval_recurrent T (gruCell d h) (gruPack m) (fun s x => gruCellSpec m x s)
    (gruCell_eval m)]
  unfold gruSequenceSpec
  rfl

end

/-- The LSTM cell with its output pattern: `(h, c, x) ↦ (h', c', h')`. -/
def lstmStep (d h : ℕ) : Arch (lstmParams d h) ([[h], [h]] ++ [[d]]) ([[h], [h]] ++ [[h]]) :=
  post (lstmCell d h) (seq (par (copy [[h]]) (id [[h]])) (par (id [[h]]) (swap [[h]] [[h]])))

/-- The LSTM unrolled over `T` steps: returns the final hidden and cell states and the hidden
states at every step. -/
def lstm (T d h : ℕ) : Arch (lstmParams d h) [[h], [h], [T, d]] [[h], [h], [T, h]] :=
  scan (S := [[h], [h]]) (x := [d]) (y := [h]) T (lstmStep d h)

/-- The parameter pack of a TorchLean LSTM. -/
def lstmPack {α : Type} [TorchLean.Storage α] {d h : ℕ} (m : LSTMSpec α d h) :
    TensorPack α (lstmParams d h) :=
  .cons m.forgetWeight (.cons m.forgetBias (.cons m.inputWeight (.cons m.inputBias
    (.cons m.candidateWeight (.cons m.candidateBias (.cons m.outputWeight
    (.cons m.outputBias .nil)))))))

/-- The LSTM cell term computes TorchLean's `lstmCellSpec`. -/
theorem lstmCell_eval {α : Type} [Scalar α] {d h : ℕ} (m : LSTMSpec α d h) (hs cs : Tensor α [h])
    (x : Tensor α [d]) :
    (lstmCell d h).eval (lstmPack m) (.cons hs (.cons cs (.cons x .nil))) =
      .cons (lstmCellSpec m x ⟨hs, cs⟩).hidden (.cons (lstmCellSpec m x ⟨hs, cs⟩).cell .nil) := by
  let cat := concatAxisSpec .scalar x hs
  let f := sigmoidSpec (addSpec (matVecMulSpec m.forgetWeight cat) m.forgetBias)
  let i := sigmoidSpec (addSpec (matVecMulSpec m.inputWeight cat) m.inputBias)
  let g := tanhSpec (addSpec (matVecMulSpec m.candidateWeight cat) m.candidateBias)
  let o := sigmoidSpec (addSpec (matVecMulSpec m.outputWeight cat) m.outputBias)
  let c := addSpec (mulSpec f cs) (mulSpec i g)
  have hG : (lstmGates d h).eval (lstmPack m) (.cons hs (.cons cs (.cons x .nil))) =
      .cons cs (.cons f (.cons i (.cons g (.cons o .nil)))) := rfl
  have hU : (lstmCellUpdate h).eval .nil (.cons cs (.cons f (.cons i (.cons g (.cons o .nil))))) =
      .cons c (.cons o .nil) := rfl
  have hO : (lstmOut h).eval .nil (.cons c (.cons o .nil)) =
      .cons (mulSpec o (tanhSpec c)) (.cons c .nil) := rfl
  rw [lstmCell, eval_post, hG]
  change (seq (lstmCellUpdate h) (lstmOut h)).eval (TensorPack.nil.append .nil) _ = _
  rw [eval_seq_append, hU, hO]
  rfl

/-- The LSTM term computes TorchLean's `lstmSequenceSpec`: final state and all outputs. -/
theorem lstm_spec_eq {α : Type} [Scalar α] {T d h : ℕ} (m : LSTMSpec α d h)
    (s₀ : LSTMState α h) (xs : Tensor α [T, d]) :
    (lstm T d h).eval (lstmPack m) (.cons s₀.hidden (.cons s₀.cell (.cons xs .nil))) =
      .cons (lstmSequenceSpec m xs s₀).2.hidden (.cons (lstmSequenceSpec m xs s₀).2.cell
        (.cons (lstmSequenceSpec m xs s₀).1 .nil)) := by
  have hmap := mapAccum_map T
    (fun s : LSTMState α h => TensorPack.cons s.hidden (.cons s.cell .nil)) s₀
    (fun i prev => let st := lstmCellSpec m (get xs i) prev; (st, st.hidden))
    (scanStep ((lstmStep d h).eval (lstmPack m)) xs)
    (by
      intro i s
      simp only [scanStep, lstmStep, eval_post, TensorPack.append, lstmCell_eval]
      rfl)
  calc (lstm T d h).eval (lstmPack m) (.cons s₀.hidden (.cons s₀.cell (.cons xs .nil)))
      = (scan (S := [[h], [h]]) (x := [d]) (y := [h]) T (lstmStep d h)).eval (lstmPack m)
          ((TensorPack.cons s₀.hidden (.cons s₀.cell .nil)).append (.cons xs .nil)) := rfl
    _ = _ := by
      rw [eval_scan, hmap]
      rfl

end OpenTheory.Grammar.Zoo
