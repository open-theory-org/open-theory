import Models.Grammar.Ops
import NN.Spec.Models.S4
import NN.Spec.Models.Mamba
import Models.Grammar.Scan
import Models.Grammar.ScanArray

/-! # State-space models (S4, gated Mamba block) as grammar terms

The diagonal S4 layer and TorchLean's gated Mamba block are recurrences: a token step
`(h, x) ↦ (h', y)` scanned over the sequence. Each step is a wiring of grammar atoms:

* S4 step: project `u = x W_in`; update `h' = A ⊙ h + B ⊙ u`; read out `C ⊙ h' + D ⊙ u`;
  project with `W_out`.
* Mamba step: the same core, with the readout multiplied by the gate `σ(x W_gate)` before the
  output projection.

`s4Step_spec_eq` and `mambaStep_spec_eq` prove that the step terms compute TorchLean's
`DiagonalS4Spec.step` and `MambaBlockSpec.step`. The sequence models `s4` and `mamba` scan the
step terms over a length-`T` sequence (`Arch.scan`); `s4_spec_eq` and `mamba_spec_eq` prove that
they compute TorchLean's `runArray` on the array of the sequence's rows: same final state, same
outputs.

TorchLean's *selective* Mamba block (`SelectiveMambaBlockSpec`, with input-dependent
discretization and a causal depthwise convolution) is not expressed here. -/

open Spec TorchLean TorchLean.Tensor NN.GraphSpec

namespace OpenTheory.Grammar.Zoo

open Arch Ops

/-! ## S4 -/

/-- Parameter ABI of the diagonal S4 layer: `W_in`, `A`, `B`, `C`, `D`, `W_out`. -/
abbrev s4Params (i s o : ℕ) : List Shape := [[i, s], [s], [s], [s], [s], [s, o]]

/-- S4 input projection `(h, x) ↦ (h, x W_in)`. -/
def s4In (i s : ℕ) : Arch [[i, s]] [[s], [i]] [[s], [s]] := par (id [[s]]) (vecMat i s)

/-- S4 core `(h, u) ↦ (h', C ⊙ h' + D ⊙ u)` with `h' = A ⊙ h + B ⊙ u`. -/
def s4Core (s : ℕ) : Arch [[s], [s], [s], [s]] [[s], [s]] [[s], [s]] :=
  seq (par (id [[s]]) (copy [[s]]))
    (seq (par (ssmStep s) (id [[s]]))
      (seq (par (copy [[s]]) (id [[s]])) (par (id [[s]]) (ssmReadout s))))

/-- S4 output projection `(h', y) ↦ (h', y W_out)`. -/
def s4Out (s o : ℕ) : Arch [[s, o]] [[s], [s]] [[s], [o]] := par (id [[s]]) (vecMat s o)

/-- The diagonal S4 token step `(h, x) ↦ (h', y)` as a wiring of atoms. -/
def s4Step (i s o : ℕ) : Arch (s4Params i s o) ([[s]] ++ [[i]]) ([[s]] ++ [[o]]) :=
  seq (s4In i s) (seq (s4Core s) (s4Out s o))

/-- The parameter pack of a TorchLean diagonal S4 layer. -/
def s4Pack {α : Type} [TorchLean.Storage α] {i s o : ℕ} (m : Models.DiagonalS4Spec α i s o) :
    TensorPack α (s4Params i s o) :=
  .cons m.inProj (.cons m.ssm.A (.cons m.ssm.B (.cons m.ssm.C (.cons m.ssm.D
    (.cons m.outProj .nil)))))

variable {α : Type} [Scalar α]

/-- The S4 step term computes TorchLean's `DiagonalS4Spec.step`. -/
theorem s4Step_spec_eq {i s o : ℕ} (m : Models.DiagonalS4Spec α i s o) (h : Tensor α [s])
    (x : Tensor α [i]) :
    (s4Step i s o).eval (s4Pack m) (.cons h (.cons x .nil)) =
      .cons (m.step h x).1 (.cons (m.step h x).2 .nil) := by
  have hp : s4Pack m = (TensorPack.cons m.inProj .nil).append
      ((TensorPack.cons m.ssm.A (.cons m.ssm.B (.cons m.ssm.C (.cons m.ssm.D .nil)))).append
        (.cons m.outProj .nil)) := rfl
  have hIn : (s4In i s).eval (.cons m.inProj .nil) (.cons h (.cons x .nil)) =
      .cons h (.cons (vecMatMulSpec x m.inProj) .nil) := rfl
  have hCore : ∀ u : Tensor α [s], (s4Core s).eval
      (.cons m.ssm.A (.cons m.ssm.B (.cons m.ssm.C (.cons m.ssm.D .nil))))
      (.cons h (.cons u .nil)) =
      .cons (m.ssm.step h u) (.cons (m.ssm.readout (m.ssm.step h u) u) .nil) := fun _ => rfl
  have hOut : ∀ h' y : Tensor α [s], (s4Out s o).eval (.cons m.outProj .nil)
      (.cons h' (.cons y .nil)) = .cons h' (.cons (vecMatMulSpec y m.outProj) .nil) :=
    fun _ _ => rfl
  rw [s4Step, hp, eval_seq_append, hIn, eval_seq_append, hCore, hOut]
  rfl

/-- The S4 layer over a sequence of length `T`: final state and the outputs at every step. -/
def s4 (T i s o : ℕ) : Arch (s4Params i s o) ([[s]] ++ [[T, i]]) ([[s]] ++ [[T, o]]) :=
  scan (S := [[s]]) (x := [i]) (y := [o]) T (s4Step i s o)

/-- A single-state scan whose step agrees with a TorchLean step function `F` computes
`Spec.scanArray F` on the rows of the sequence. -/
theorem scan_eq_scanArray {ps : List Shape} {s i o T : ℕ}
    (cell : Arch ps ([[s]] ++ [[i]]) ([[s]] ++ [[o]])) (p : TensorPack α ps)
    (F : Tensor α [s] → Tensor α [i] → Tensor α [s] × Tensor α [o])
    (hF : ∀ h x, cell.eval p (.cons h (.cons x .nil)) = .cons (F h x).1 (.cons (F h x).2 .nil))
    (h₀ : Tensor α [s]) (xs : Tensor α [T, i]) :
    let out := (scan (S := [[s]]) (x := [i]) (y := [o]) T cell).eval p (.cons h₀ (.cons xs .nil))
    Spec.scanArray F h₀ (Array.ofFn fun t => get xs t) =
      (out.head, Array.ofFn fun t => get out.tail.head t) := by
  have hmap := mapAccum_map T (fun h : Tensor α [s] => TensorPack.cons h .nil) h₀
    (fun t h => F h (get xs t)) (scanStep (cell.eval p) xs)
    (by
      intro t h
      simp only [scanStep, TensorPack.append, hF]
      rfl)
  have hout : (scan (S := [[s]]) (x := [i]) (y := [o]) T cell).eval p (.cons h₀ (.cons xs .nil)) =
      scanOut (Sequence.mapAccum T (TensorPack.cons h₀ .nil) (scanStep (cell.eval p) xs)) :=
    eval_scan T cell p (.cons h₀ .nil) xs
  simp only [hout, hmap, scanArray_ofFn, scanOut, TensorPack.append, TensorPack.head,
    TensorPack.tail, get_dim]

/-- The S4 term computes TorchLean's `DiagonalS4Spec.runArray` on the rows of the sequence. -/
theorem s4_spec_eq {T i s o : ℕ} (m : Models.DiagonalS4Spec α i s o) (h₀ : Tensor α [s])
    (xs : Tensor α [T, i]) :
    let out := (s4 T i s o).eval (s4Pack m) (.cons h₀ (.cons xs .nil))
    m.runArray h₀ (Array.ofFn fun t => get xs t) =
      (out.head, Array.ofFn fun t => get out.tail.head t) :=
  scan_eq_scanArray (s4Step i s o) (s4Pack m) m.step (s4Step_spec_eq m) h₀ xs

/-! ## Gated Mamba block -/

/-- Parameter ABI of the gated Mamba block: `W_in`, `W_gate`, `A`, `B`, `C`, `D`, `W_out`. -/
abbrev mambaParams (i s o : ℕ) : List Shape := [[i, s], [i, s], [s], [s], [s], [s], [s, o]]

/-- Mamba input stage `(h, x) ↦ (h, x W_in, σ(x W_gate))`. -/
def mambaIn (i s : ℕ) : Arch [[i, s], [i, s]] ([[s]] ++ [[i]]) [[s], [s], [s]] :=
  seq (par (id [[s]]) (copy [[i]]))
    (par (id [[s]]) (par (vecMat i s) (seq (vecMat i s) (act .sigmoid [s]))))

/-- Mamba state update `(h, u, g) ↦ (A ⊙ h + B ⊙ u, u, g)`. -/
def mambaUpdate (s : ℕ) : Arch [[s], [s]] [[s], [s], [s]] [[s], [s], [s]] :=
  seq (par (par (id [[s]]) (copy [[s]])) (id [[s]])) (par (ssmStep s) (id [[s], [s]]))

/-- Mamba gated readout `(h', u, g) ↦ (h', (C ⊙ h' + D ⊙ u) ⊙ g)`. -/
def mambaRead (s : ℕ) : Arch [[s], [s]] [[s], [s], [s]] [[s], [s]] :=
  seq (par (copy [[s]]) (id [[s], [s]]))
    (seq (par (id [[s]]) (par (ssmReadout s) (id [[s]])))
      (par (id [[s]]) (mul [s])))

/-- The gated Mamba token step `(h, x) ↦ (h', ((C ⊙ h' + D ⊙ u) ⊙ σ(x W_gate)) W_out)` with
`u = x W_in` and `h' = A ⊙ h + B ⊙ u`. -/
def mambaStep (i s o : ℕ) : Arch (mambaParams i s o) ([[s]] ++ [[i]]) ([[s]] ++ [[o]]) :=
  seq (mambaIn i s) (seq (mambaUpdate s) (seq (mambaRead s) (par (id [[s]]) (vecMat s o))))

/-- The parameter pack of a TorchLean gated Mamba block. -/
def mambaPack {β : Type} [TorchLean.Storage β] {i s o : ℕ} (m : Models.MambaBlockSpec β i s o) :
    TensorPack β (mambaParams i s o) :=
  .cons m.inProj (.cons m.gateProj (.cons m.ssm.A (.cons m.ssm.B (.cons m.ssm.C (.cons m.ssm.D
    (.cons m.outProj .nil))))))

/-- The Mamba step term computes TorchLean's `MambaBlockSpec.step`. -/
theorem mambaStep_spec_eq {i s o : ℕ} (m : Models.MambaBlockSpec α i s o) (h : Tensor α [s])
    (x : Tensor α [i]) :
    (mambaStep i s o).eval (mambaPack m) (.cons h (.cons x .nil)) =
      .cons (m.step h x).1 (.cons (m.step h x).2 .nil) := by
  have hp : mambaPack m = (TensorPack.cons m.inProj (.cons m.gateProj .nil)).append
      ((TensorPack.cons m.ssm.A (.cons m.ssm.B .nil)).append
        ((TensorPack.cons m.ssm.C (.cons m.ssm.D .nil)).append (.cons m.outProj .nil))) := rfl
  have hIn : (mambaIn i s).eval (.cons m.inProj (.cons m.gateProj .nil)) (.cons h (.cons x .nil))
      = .cons h (.cons (vecMatMulSpec x m.inProj) (.cons (m.gate x) .nil)) := rfl
  have hUp : ∀ u g : Tensor α [s], (mambaUpdate s).eval (.cons m.ssm.A (.cons m.ssm.B .nil))
      (.cons h (.cons u (.cons g .nil))) = .cons (m.ssm.step h u) (.cons u (.cons g .nil)) :=
    fun _ _ => rfl
  have hRead : ∀ h' u g : Tensor α [s], (mambaRead s).eval (.cons m.ssm.C (.cons m.ssm.D .nil))
      (.cons h' (.cons u (.cons g .nil))) =
        .cons h' (.cons (Tensor.mulSpec (m.ssm.readout h' u) g) .nil) := fun _ _ _ => rfl
  rw [mambaStep, hp, eval_seq_append, hIn, eval_seq_append, hUp, eval_seq_append, hRead]
  rfl

/-- The gated Mamba block over a sequence of length `T`. -/
def mamba (T i s o : ℕ) : Arch (mambaParams i s o) ([[s]] ++ [[T, i]]) ([[s]] ++ [[T, o]]) :=
  scan (S := [[s]]) (x := [i]) (y := [o]) T (mambaStep i s o)

/-- The Mamba term computes TorchLean's `MambaBlockSpec.runArray` on the rows of the sequence. -/
theorem mamba_spec_eq {T i s o : ℕ} (m : Models.MambaBlockSpec α i s o) (h₀ : Tensor α [s])
    (xs : Tensor α [T, i]) :
    let out := (mamba T i s o).eval (mambaPack m) (.cons h₀ (.cons xs .nil))
    m.runArray h₀ (Array.ofFn fun t => get xs t) =
      (out.head, Array.ofFn fun t => get out.tail.head t) :=
  scan_eq_scanArray (mambaStep i s o) (mambaPack m) m.step (mambaStep_spec_eq m) h₀ xs

end OpenTheory.Grammar.Zoo
