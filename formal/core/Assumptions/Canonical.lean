import Assumptions.Sampling
import Mathlib.Probability.Kernel.Representation

/-! # Canonical forms of the assumption space

This file shows that the world axes of the assumption space (`Assumptions.Basic`) lose nothing
and puts each of them in one canonical form: a **deterministic map applied to uniform noise on
`unitInterval`**.

* `population_canonical`: every input law on a standard Borel space is `volume.map f` for a
  measurable `f : unitInterval → X`.
* `task_canonical`: every Markov task kernel into a standard Borel space is
  `x ↦ volume.map (g x)` for a jointly measurable `g : X → unitInterval → Y`.
* `example_canonical`: every law of one example on `X × Y` is `dataLaw P κ` with `P` and `κ` in
  these forms.
* The sampling axis. A `Chain` of length `n` is a family of Markov kernels, the `i`-th one
  drawing example `i` given the first `i` examples; `chainLaw` is the dataset law it generates.
  `sampling_canonical` shows that every dataset law of a standard Borel example space is a
  `chainLaw` (iterated disintegration), and `sampling_noise_canonical` puts each step in noise
  form.
* Dimensions of sampling as predicates on a chain: `Chain.IgnoresPast` (independent examples),
  `Chain.IdenticalSteps` (identically distributed examples) and `Chain.Markov` (each example
  depends on the past only through the previous one). IID sampling is exactly a chain of Markov
  kernels that ignores the past with identical steps (`exists_iid_iff_exists_chain`,
  `iid_exists_chain`, `exists_iid_of_chain`); independent sampling is a chain of
  constant kernels (`chainLaw_const`, `independent_iff_chainLaw`). Pool rules and corruption are
  primitives of `Assumptions.Sampling` and are not redone here.

These are structural results on the assumption space, not theorems of one pillar (T1–T6): they
justify that a region defined by primitives of the population, task and sampling axes ranges
over all data-generating processes of the schema. -/

noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped unitInterval

namespace OpenTheory.Assumptions.Canonical

/-! ## Population, task and one example -/

section Axes

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Population in canonical form**: every probability law on a nonempty standard Borel space is
the image of the uniform law on `[0, 1]` by a measurable map (Mathlib
`Measure.exists_measurable_map_eq`). -/
theorem population_canonical [StandardBorelSpace X] [Nonempty X] (P : Measure X)
    [IsProbabilityMeasure P] : ∃ f : I → X, Measurable f ∧ volume.map f = P :=
  P.exists_measurable_map_eq

/-- **Task in canonical form**: every Markov kernel into a nonempty standard Borel space is a
jointly measurable map applied to uniform noise on `[0, 1]` (Mathlib
`Kernel.exists_measurable_map_eq_unitInterval`). -/
theorem task_canonical [StandardBorelSpace Y] [Nonempty Y] (κ : Kernel X Y) [IsMarkovKernel κ] :
    ∃ g : X → I → Y, Measurable (uncurry g) ∧ ∀ x, volume.map (g x) = κ x :=
  κ.exists_measurable_map_eq_unitInterval

/-- **One example in canonical form**: every probability law on `X × Y` (standard Borel,
nonempty) is the population `P` followed by the task `κ`, with `P = volume.map f` and
`κ x = volume.map (g x)` for measurable maps `f`, `g` of uniform noise. -/
theorem example_canonical [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y]
    [Nonempty Y] (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    ∃ (P : Measure X) (κ : Kernel X Y) (f : I → X) (g : X → I → Y),
      IsProbabilityMeasure P ∧ IsMarkovKernel κ ∧ dataLaw P κ = ρ ∧
      Measurable f ∧ volume.map f = P ∧ Measurable (uncurry g) ∧
      ∀ x, volume.map (g x) = κ x := by
  -- the pair of `exists_population_task`: the input marginal and the conditional kernel
  obtain ⟨f, hf, hfP⟩ := population_canonical ρ.fst
  obtain ⟨g, hg, hgκ⟩ := task_canonical ρ.condKernel
  exact ⟨ρ.fst, ρ.condKernel, f, g, inferInstance, inferInstance, ρ.disintegrate ρ.condKernel,
    hf, hfP, hg, hgκ⟩

end Axes

/-! ## The sampling chain -/

section Chain

variable {Z : Type*} [MeasurableSpace Z] {n : ℕ}

/-- A sampling chain of length `n` on the example space `Z`: for each `i : Fin n`, a kernel
drawing example `i` given the first `i` examples. -/
abbrev Chain (Z : Type*) [MeasurableSpace Z] (n : ℕ) := (i : Fin n) → Kernel (Fin i → Z) Z

/-- Append one example to a dataset of size `n`: `(d, z) ↦ Fin.snoc d z`. -/
def snocPair (n : ℕ) (p : (Fin n → Z) × Z) : Fin (n + 1) → Z :=
  Fin.snoc (α := fun _ => Z) p.1 p.2

@[fun_prop]
theorem measurable_snocPair : Measurable (snocPair (Z := Z) n) := by
  refine measurable_pi_iff.mpr fun i => ?_
  induction i using Fin.lastCases with
  | last => simp only [snocPair, Fin.snoc_last]; fun_prop
  | cast j => simp only [snocPair, Fin.snoc_castSucc]; fun_prop

/-- The chain restricted to its first `n` steps. -/
def Chain.init (κ : Chain Z (n + 1)) : Chain Z n := fun j => κ j.castSucc

instance (κ : Chain Z (n + 1)) [h : ∀ i, IsMarkovKernel (κ i)] (j : Fin n) :
    IsMarkovKernel (κ.init j) := h j.castSucc

/-- The dataset law generated by a chain: draw example `0`, then example `1` given example `0`,
and so on; the step from `n` to `n + 1` examples is `(chainLaw κ.init ⊗ₘ κ (last n)).map snoc`. -/
def chainLaw : {n : ℕ} → Chain Z n → Measure (Fin n → Z)
  | 0, _ => Measure.dirac Fin.elim0
  | n + 1, κ => ((chainLaw κ.init) ⊗ₘ κ (Fin.last n)).map (snocPair n)

@[simp]
theorem chainLaw_zero (κ : Chain Z 0) : chainLaw κ = Measure.dirac Fin.elim0 := rfl

theorem chainLaw_succ (κ : Chain Z (n + 1)) :
    chainLaw κ = ((chainLaw κ.init) ⊗ₘ κ (Fin.last n)).map (snocPair n) := rfl

/-- A chain of Markov kernels generates a probability law. -/
instance isProbabilityMeasure_chainLaw :
    ∀ {n : ℕ} (κ : Chain Z n) [∀ i, IsMarkovKernel (κ i)], IsProbabilityMeasure (chainLaw κ)
  | 0, _, _ => by rw [chainLaw_zero]; infer_instance
  | n + 1, κ, _ => by
    have := isProbabilityMeasure_chainLaw (n := n) κ.init
    rw [chainLaw_succ]
    infer_instance

/-- On the empty index type, a probability law is the Dirac mass at the empty dataset. -/
theorem eq_dirac_of_fin_zero (S : Measure (Fin 0 → Z)) [IsProbabilityMeasure S] :
    S = Measure.dirac Fin.elim0 := by
  ext s hs
  by_cases h : (Fin.elim0 : Fin 0 → Z) ∈ s
  · have hs' : s = Set.univ := Set.eq_univ_of_forall fun x => by
      rwa [Subsingleton.elim x Fin.elim0]
    simp [hs']
  · have hs' : s = ∅ := Set.eq_empty_of_forall_notMem fun x hx => h (by
      rwa [Subsingleton.elim x Fin.elim0] at hx)
    simp [hs']

/-- Split a dataset of size `n + 1` into its first `n` examples and its last one. -/
def initLast (n : ℕ) (d : Fin (n + 1) → Z) : (Fin n → Z) × Z := (Fin.init d, d (Fin.last n))

@[fun_prop]
theorem measurable_initLast : Measurable (initLast (Z := Z) n) :=
  (measurable_pi_iff.mpr fun _ => measurable_pi_apply _).prodMk (measurable_pi_apply _)

omit [MeasurableSpace Z] in
theorem snocPair_initLast (d : Fin (n + 1) → Z) : snocPair n (initLast n d) = d :=
  Fin.snoc_init_self d

/-- **Sampling in canonical form**: every probability law of a dataset of `n` examples from a
standard Borel space is generated by a chain of Markov kernels, example `i` drawn given the
first `i` (iterated disintegration with `Measure.condKernel`). -/
theorem sampling_canonical [StandardBorelSpace Z] [Nonempty Z] :
    ∀ {n : ℕ} (S : Measure (Fin n → Z)) [IsProbabilityMeasure S],
      ∃ κ : Chain Z n, (∀ i, IsMarkovKernel (κ i)) ∧ chainLaw κ = S
  | 0, S, _ => ⟨fun i => i.elim0, fun i => i.elim0, (eq_dirac_of_fin_zero S).symm⟩
  | n + 1, S, _ => by
    set μ := S.map (initLast n)
    obtain ⟨κ', hκ', hS'⟩ := sampling_canonical (n := n) μ.fst
    let κ : Chain Z (n + 1) :=
      Fin.lastCases (motive := fun i : Fin (n + 1) => Kernel (Fin i → Z) Z) μ.condKernel κ'
    have hinit : κ.init = κ' := by
      funext j
      simp [Chain.init, κ]
    have hlast : κ (Fin.last n) = μ.condKernel := by simp [κ]
    refine ⟨κ, fun i => ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => rw [hlast]; infer_instance
      | cast j => simpa [κ] using hκ' j
    · rw [chainLaw_succ, hinit, hlast, hS', Measure.disintegrate, Measure.map_map (by fun_prop)
        (by fun_prop)]
      conv_rhs => rw [← Measure.map_id (μ := S)]
      congr 1
      funext d
      exact snocPair_initLast d

/-- **Sampling in noise form**: every dataset law of a standard Borel example space is generated
by a chain whose step `i` is a jointly measurable map `h i` of the first `i` examples and of
uniform noise on `[0, 1]`. -/
theorem sampling_noise_canonical [StandardBorelSpace Z] [Nonempty Z] (S : Measure (Fin n → Z))
    [IsProbabilityMeasure S] :
    ∃ (κ : Chain Z n) (h : (i : Fin n) → (Fin i → Z) → I → Z),
      (∀ i, IsMarkovKernel (κ i)) ∧ chainLaw κ = S ∧
      (∀ i, Measurable (uncurry (h i))) ∧ ∀ i x, volume.map (h i x) = κ i x := by
  obtain ⟨κ, hκ, hS⟩ := sampling_canonical S
  have := fun i => task_canonical (κ i)
  choose h hh hhκ using this
  exact ⟨κ, h, hκ, hS, hh, hhκ⟩

/-- **The whole dataset as one map of uniform noise**: every dataset law of a standard Borel
example space is `volume.map F` for a measurable `F : [0, 1] → (Fin n → Z)` (the product
`Fin n → Z` is standard Borel). The chain form `sampling_noise_canonical` refines this by
drawing the examples one at a time. -/
theorem sampling_uniform_canonical [StandardBorelSpace Z] [Nonempty Z] (S : Measure (Fin n → Z))
    [IsProbabilityMeasure S] : ∃ F : I → Fin n → Z, Measurable F ∧ volume.map F = S :=
  population_canonical S

end Chain

/-! ## Dimensions of sampling -/

section Dimensions

variable {Z : Type*} [MeasurableSpace Z] {n : ℕ}

/-- A chain of constant kernels generates the product law: drawing each example from its own law,
ignoring the past, is independent sampling. -/
theorem chainLaw_const :
    ∀ {n : ℕ} (μ : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (μ i)],
      chainLaw (fun i => Kernel.const (Fin i → Z) (μ i)) = Measure.pi μ
  | 0, μ, _ => by
    rw [chainLaw_zero, eq_dirac_of_fin_zero (Measure.pi μ)]
  | n + 1, μ, _ => by
    have ih := chainLaw_const (n := n) (fun j => μ j.castSucc)
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [chainLaw_succ]
    change ((chainLaw fun j : Fin n => Kernel.const (Fin j → Z) (μ j.castSucc)) ⊗ₘ
      Kernel.const (Fin n → Z) (μ (Fin.last n))).map (snocPair n) _ = _
    rw [ih, Measure.compProd_const, Measure.map_apply measurable_snocPair
      (MeasurableSet.univ_pi hs)]
    have hpre : snocPair n ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun j => s j.castSucc) ×ˢ s (Fin.last n) := by
      ext ⟨d, z⟩
      simp [snocPair, Fin.forall_fin_succ']
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]

namespace Chain

/-- The chain ignores the past: each example `i` is drawn from a fixed law `μ i`, whatever the
previous examples are. -/
def IgnoresPast (κ : Chain Z n) : Prop :=
  ∃ μ : Fin n → Measure Z, ∀ i, κ i = Kernel.const (Fin i → Z) (μ i)

/-- Identical steps: every example has the same law under the generated dataset law
(identically distributed examples). -/
def IdenticalSteps (κ : Chain Z n) : Prop :=
  ∀ i j : Fin n, (chainLaw κ).map (eval i) = (chainLaw κ).map (eval j)

/-- The chain is Markov: example `i` depends on the previous examples only through example
`i - 1` (two pasts that agree on their last example give the same law). -/
def Markov (κ : Chain Z n) : Prop :=
  ∀ (i : Fin n) (x y : Fin i → Z), (∀ j : Fin i, (j : ℕ) + 1 = i → x j = y j) → κ i x = κ i y

/-- A chain that ignores the past is Markov. -/
theorem IgnoresPast.markov {κ : Chain Z n} (h : κ.IgnoresPast) : κ.Markov := by
  obtain ⟨μ, hμ⟩ := h
  intro i x y _
  simp [hμ]

/-- A chain of Markov kernels that ignores the past generates a product of probability laws. -/
theorem IgnoresPast.exists_eq_pi [Nonempty Z] {κ : Chain Z n} [∀ i, IsMarkovKernel (κ i)]
    (h : κ.IgnoresPast) :
    ∃ μ : Fin n → Measure Z, (∀ i, IsProbabilityMeasure (μ i)) ∧
      (∀ i, κ i = Kernel.const (Fin i → Z) (μ i)) ∧ chainLaw κ = Measure.pi μ := by
  obtain ⟨μ, hμ⟩ := h
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun i => by
    have : IsProbabilityMeasure (κ i fun _ => Classical.arbitrary Z) := inferInstance
    rwa [hμ i, Kernel.const_apply] at this
  have hκ : κ = fun i : Fin n => Kernel.const (Fin i → Z) (μ i) := funext hμ
  refine ⟨μ, hprob, hμ, ?_⟩
  rw [hκ, chainLaw_const]

end Chain

/-- The law of example `i` under a product of probability laws is the `i`-th factor. -/
theorem pi_map_eval_of_prob (μ : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (μ i)]
    (i : Fin n) : (Measure.pi μ).map (eval i) = μ i := by
  classical
  rw [Measure.pi_map_eval]
  simp

/-- **IID is "ignores the past" plus "identical steps"**: a dataset law is `n` independent draws
from one probability law iff it is generated by a chain of Markov kernels that ignores the past
and has identically distributed steps. -/
theorem exists_iid_iff_exists_chain [Nonempty Z] (S : Measure (Fin n → Z)) :
    (∃ ρ : Measure Z, IsProbabilityMeasure ρ ∧ S = Measure.pi fun _ => ρ) ↔
      ∃ κ : Chain Z n, (∀ i, IsMarkovKernel (κ i)) ∧ κ.IgnoresPast ∧ κ.IdenticalSteps ∧
        chainLaw κ = S := by
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    have hS := chainLaw_const (Z := Z) (n := n) fun _ => ρ
    refine ⟨fun i => Kernel.const (Fin i → Z) ρ, fun _ => inferInstance,
      ⟨fun _ => ρ, fun _ => rfl⟩, fun i j => ?_, hS⟩
    rw [hS, pi_map_eval_of_prob, pi_map_eval_of_prob]
  · rintro ⟨κ, hκ, hpast, hid, rfl⟩
    obtain ⟨μ, hμ, -, hpi⟩ := hpast.exists_eq_pi
    have hmarg : ∀ i, (chainLaw κ).map (eval i) = μ i := fun i => by
      rw [hpi, pi_map_eval_of_prob]
    by_cases hn : n = 0
    · subst hn
      refine ⟨Measure.dirac (Classical.arbitrary Z), inferInstance, ?_⟩
      rw [hpi]
      congr 1
      funext i
      exact i.elim0
    · refine ⟨μ ⟨0, Nat.pos_of_ne_zero hn⟩, hμ _, ?_⟩
      rw [hpi]
      congr 1
      funext i
      rw [← hmarg, ← hmarg, hid]

/-- Independent sampling (`Sampling.Independent`) is the chain of constant kernels. -/
theorem independent_iff_chainLaw {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Fin n → Measure (X × Y)) [∀ i, IsProbabilityMeasure (ρ i)]
    (S : Measure (Fin n → X × Y)) :
    Sampling.Independent ρ S ↔ S = chainLaw fun i => Kernel.const (Fin i → X × Y) (ρ i) := by
  rw [chainLaw_const]
  rfl

/-- IID sampling (`Sampling.IID`) is the chain of the constant kernels of `ρ`. -/
theorem iid_iff_chainLaw {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (S : Measure (Fin n → X × Y)) :
    Sampling.IID ρ S ↔ S = chainLaw fun i => Kernel.const (Fin i → X × Y) ρ := by
  rw [chainLaw_const (fun _ => ρ)]
  rfl

/-- IID sampling is generated by a chain of Markov kernels that ignores the past and has
identical steps. -/
theorem iid_exists_chain {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : Measure (Fin n → X × Y)} (h : Sampling.IID ρ S) :
    ∃ κ : Chain (X × Y) n, (∀ i, IsMarkovKernel (κ i)) ∧ κ.IgnoresPast ∧ κ.IdenticalSteps ∧
      chainLaw κ = S := by
  have hS := (iid_iff_chainLaw ρ S).1 h
  refine ⟨fun i => Kernel.const (Fin i → X × Y) ρ, fun _ => inferInstance,
    ⟨fun _ => ρ, fun _ => rfl⟩, fun i j => ?_, hS.symm⟩
  rw [chainLaw_const (fun _ => ρ), pi_map_eval_of_prob, pi_map_eval_of_prob]

/-- Conversely, a chain of Markov kernels that ignores the past and has identical steps
generates IID sampling from some probability law. -/
theorem exists_iid_of_chain {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty X]
    [Nonempty Y] (κ : Chain (X × Y) n) [∀ i, IsMarkovKernel (κ i)] (hpast : κ.IgnoresPast)
    (hid : κ.IdenticalSteps) :
    ∃ ρ : Measure (X × Y), IsProbabilityMeasure ρ ∧ Sampling.IID ρ (chainLaw κ) :=
  (exists_iid_iff_exists_chain (chainLaw κ)).2 ⟨κ, inferInstance, hpast, hid, rfl⟩

end Dimensions

end OpenTheory.Assumptions.Canonical
