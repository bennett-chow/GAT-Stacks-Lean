/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.CompactIntegralJets
import RicciFlow.Analysis.Calculus.SmoothVaryingCompositionContinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Smooth oriented interval integrals with moving endpoints on an open domain. -/

noncomputable section
open Set MeasureTheory Topology
open scoped ContDiff

attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

private instance : IsFiniteMeasure (volume : Measure (Icc (0 : ℝ) 1)) where
  measure_univ_lt_top := by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem intervalIntegral_eq_unit_integral (f : ℝ → F) (a b : ℝ) :
    (∫ t in a..b, f t) =
      (b - a) • ∫ s : Icc (0 : ℝ) 1, f ((b - a) * s + a) := by
  rw [integral_subtype measurableSet_Icc (fun s : ℝ => f ((b - a) * s + a)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp

/-- Smooth moving endpoints preserve the regularity of an actual oriented integral.
The entire interval lies in the integrand domain; endpoints may cross or coincide.
As in Mathlib, the Bochner integral is totalized to zero for an incomplete codomain. -/
theorem contDiffOn_intervalIntegral {n : ℕ∞} {U : Set E} {Ω : Set (E × ℝ)}
    (hU : IsOpen U) (hΩ : IsOpen Ω) {f : E × ℝ → F}
    (hf : ContDiffOn ℝ n f Ω) {a b : E → ℝ}
    (ha : ContDiffOn ℝ n a U) (hb : ContDiffOn ℝ n b U)
    (hseg : ∀ x ∈ U, ∀ t ∈ uIcc (a x) (b x), (x, t) ∈ Ω) :
    ContDiffOn ℝ n (fun x => ∫ t in a x..b x, f (x, t)) U := by
  let A : E × ℝ → E × ℝ := fun z => (z.1, (b z.1 - a z.1) * z.2 + a z.1)
  have hA : ContDiffOn ℝ n A (U ×ˢ univ) :=
    contDiffOn_fst.prodMk (((hb.comp contDiffOn_fst (fun _ hz => hz.1)).sub
      (ha.comp contDiffOn_fst (fun _ hz => hz.1))).mul contDiffOn_snd |>.add
      (ha.comp contDiffOn_fst (fun _ hz => hz.1)))
  let D := (U ×ˢ (univ : Set ℝ)) ∩ A ⁻¹' Ω
  have hD : IsOpen D := hA.continuousOn.isOpen_inter_preimage (hU.prod isOpen_univ) hΩ
  have hsub : U ×ˢ Icc (0 : ℝ) 1 ⊆ D := by
    intro z hz
    refine ⟨⟨hz.1, mem_univ _⟩, hseg z.1 hz.1 _ ?_⟩
    rcases le_total (a z.1) (b z.1) with hab | hba
    · rw [uIcc_of_le hab]
      constructor <;> nlinarith [hz.2.1, hz.2.2]
    · rw [uIcc_of_ge hba]
      constructor <;> nlinarith [hz.2.1, hz.2.2]
  have hcomp : ContDiffOn ℝ n (f ∘ A) D :=
    hf.comp (hA.mono inter_subset_left) (fun _ hz => hz.2)
  have hi := DifferentialGeometry.Integral.Measure.contDiffOn_integral_subtype_of_isCompact
    n isCompact_Icc (volume : Measure (Icc (0 : ℝ) 1)) hU hD hsub hcomp
  apply ((hb.sub ha).smul hi).congr
  intro x _
  exact intervalIntegral_eq_unit_integral (fun t => f (x, t)) (a x) (b x)

variable {P : Type*} [TopologicalSpace P]

private theorem constant_jets {Q F : Type*} [TopologicalSpace Q]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a : Q → F} (ha : Continuous a) (n : ℕ) :
    Continuous (fun q : Q × E => iteratedFDeriv ℝ n (fun _ : E => a q.1) q.2) := by
  cases n with
  | zero =>
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
      (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp (ha.comp continuous_fst)
  | succ n => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply] using
      (continuous_const : Continuous (fun _ : Q × E => (0 : E [×n + 1]→L[ℝ] F)))

private theorem affine_jets {U : Set E} (hU : IsOpen U) {a b : P → E → ℝ}
    (ha : ∀ p, ContDiffOn ℝ ∞ (a p) U) (hb : ∀ p, ContDiffOn ℝ ∞ (b p) U)
    (haj : ∀ j, ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (a q.1) q.2) (univ ×ˢ U))
    (hbj : ∀ j, ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (b q.1) q.2) (univ ×ˢ U))
    (n : ℕ) : ContinuousOn (fun q : (P × Icc (0 : ℝ) 1) × E =>
      iteratedFDeriv ℝ n (fun x => (x, (b q.1.1 x - a q.1.1 x) * q.1.2 + a q.1.1 x)) q.2)
      (univ ×ˢ U) := by
  let Q := P × Icc (0 : ℝ) 1
  have haj' (j : ℕ) : ContinuousOn (fun q : Q × E =>
      iteratedFDeriv ℝ j (a q.1.1) q.2) (univ ×ˢ U) :=
    (haj j).comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
      (fun _ hq => ⟨mem_univ _, hq.2⟩)
  have hbj' (j : ℕ) : ContinuousOn (fun q : Q × E =>
      iteratedFDeriv ℝ j (b q.1.1) q.2) (univ ×ˢ U) :=
    (hbj j).comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
      (fun _ hq => ⟨mem_univ _, hq.2⟩)
  let B : Q → E → E × (ℝ × (ℝ × ℝ)) :=
    fun q x => (x, (a q.1 x, (b q.1 x, q.2)))
  have hB (q : Q) : ContDiffOn ℝ ∞ (B q) U :=
    contDiffOn_id.prodMk ((ha q.1).prodMk ((hb q.1).prodMk contDiffOn_const))
  have hBj (j : ℕ) : ContinuousOn
      (fun q : Q × E => iteratedFDeriv ℝ j (B q.1) q.2) (univ ×ˢ U) :=
    continuousOn_iteratedFDeriv_prodMk hU
      (fun _ : Q => (contDiffOn_id : ContDiffOn ℝ ∞ (id : E → E) U))
      (fun q : Q => (ha q.1).prodMk ((hb q.1).prodMk contDiffOn_const))
      (continuousOn_iteratedFDeriv_const (P := Q) hU
        (contDiffOn_id : ContDiffOn ℝ ∞ (id : E → E) U))
      (fun k => continuousOn_iteratedFDeriv_prodMk hU (fun q : Q => ha q.1)
        (fun q : Q => (hb q.1).prodMk contDiffOn_const) haj'
        (fun l => continuousOn_iteratedFDeriv_prodMk hU (fun q : Q => hb q.1)
          (fun _ => contDiffOn_const) hbj'
          (fun m => (constant_jets
            (continuous_subtype_val.comp continuous_snd) m).continuousOn) l) k) j
  let G : E × (ℝ × (ℝ × ℝ)) → E × ℝ :=
    fun z => (z.1, (z.2.2.1 - z.2.1) * z.2.2.2 + z.2.1)
  have hG : ContDiff ℝ ∞ G := by fun_prop
  exact continuousOn_iteratedFDeriv_comp hU isOpen_univ hB
    (fun _ => hG.contDiffOn) (fun _ _ _ => mem_univ _) hBj
    (continuousOn_iteratedFDeriv_const isOpen_univ hG.contDiffOn) n

/-- Smooth moving endpoints preserve continuity of every actual spatial derivative in an
arbitrary topological parameter. No differentiability of that parameter is required. -/
theorem continuousOn_iteratedFDeriv_intervalIntegral [CompleteSpace F]
    {U : Set E} {Ω : Set (E × ℝ)} (hU : IsOpen U) (hΩ : IsOpen Ω)
    {f : P → E × ℝ → F} (hf : ∀ p, ContDiffOn ℝ ∞ (f p) Ω)
    (hfj : ∀ j, ContinuousOn
      (fun q : P × (E × ℝ) => iteratedFDeriv ℝ j (f q.1) q.2) (univ ×ˢ Ω))
    {a b : P → E → ℝ}
    (ha : ∀ p, ContDiffOn ℝ ∞ (a p) U) (hb : ∀ p, ContDiffOn ℝ ∞ (b p) U)
    (haj : ∀ j, ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (a q.1) q.2)
      (univ ×ˢ U))
    (hbj : ∀ j, ContinuousOn (fun q : P × E => iteratedFDeriv ℝ j (b q.1) q.2)
      (univ ×ˢ U))
    (hseg : ∀ p x, x ∈ U → ∀ t ∈ uIcc (a p x) (b p x), (x, t) ∈ Ω) (n : ℕ) :
    ContinuousOn (fun q : P × E =>
      iteratedFDeriv ℝ n (fun x => ∫ t in a q.1 x..b q.1 x, f q.1 (x, t)) q.2)
      (univ ×ˢ U) := by
  let Q := P × Icc (0 : ℝ) 1
  let A : Q → E → E × ℝ :=
    fun q x => (x, (b q.1 x - a q.1 x) * q.2 + a q.1 x)
  have hA (q : Q) : ContDiffOn ℝ ∞ (A q) U :=
    contDiffOn_id.prodMk (((hb q.1).sub (ha q.1)).mul contDiffOn_const |>.add (ha q.1))
  have hmap (q : Q) : MapsTo (A q) U Ω := by
    intro x hx
    apply hseg q.1 x hx
    rcases le_total (a q.1 x) (b q.1 x) with hab | hba
    · rw [uIcc_of_le hab]
      constructor <;> nlinarith [q.2.property.1, q.2.property.2]
    · rw [uIcc_of_ge hba]
      constructor <;> nlinarith [q.2.property.1, q.2.property.2]
  have hf' (j : ℕ) : ContinuousOn
      (fun q : Q × (E × ℝ) => iteratedFDeriv ℝ j (f q.1.1) q.2) (univ ×ˢ Ω) :=
    (hfj j).comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
      (fun _ hq => ⟨mem_univ _, hq.2⟩)
  have hc (j : ℕ) : ContinuousOn (fun q : Q × E =>
      iteratedFDeriv ℝ j (f q.1.1 ∘ A q.1) q.2) (univ ×ˢ U) :=
    continuousOn_iteratedFDeriv_comp hU hΩ hA (fun q : Q => hf q.1) hmap
      (affine_jets hU ha hb haj hbj) hf' j
  let B : P → E → Icc (0 : ℝ) 1 → F :=
    fun p x s => f p (x, (b p x - a p x) * s + a p x)
  have hBs (p : P) (s : Icc (0 : ℝ) 1) : ContDiffOn ℝ ∞ (fun x => B p x s) U :=
    (hf p).comp (hA (p, s)) (hmap (p, s))
  have hBj (j : ℕ) : ContinuousOn (fun q : (P × E) × Icc (0 : ℝ) 1 =>
      iteratedFDeriv ℝ j (fun x => B q.1.1 x q.2) q.1.2) ((univ ×ˢ U) ×ˢ univ) :=
    (hc j).comp (by fun_prop : ContinuousOn
      (fun q : (P × E) × Icc (0 : ℝ) 1 => ((q.1.1, q.2), q.1.2))
      ((univ ×ˢ U) ×ˢ univ)) (fun _ hq => ⟨mem_univ _, hq.1.2⟩)
  let J : P → E → F := fun p x => ∫ s : Icc (0 : ℝ) 1, B p x s
  have hJs (p : P) : ContDiffOn ℝ ∞ (J p) U := by
    apply DifferentialGeometry.Integral.Measure.contDiffOn_integral_compactOn volume hU (hBs p)
    intro j
    exact (hBj j).comp (by fun_prop : ContinuousOn
      (fun q : E × Icc (0 : ℝ) 1 => ((p, q.1), q.2)) (U ×ˢ univ))
      (fun _ hq => ⟨⟨mem_univ _, hq.1⟩, hq.2⟩)
  have hJj (j : ℕ) : ContinuousOn
      (fun q : P × E => iteratedFDeriv ℝ j (J q.1) q.2) (univ ×ˢ U) :=
    DifferentialGeometry.Integral.Measure.continuousOn_iteratedFDeriv_integral_compactOn
      volume hU hBs hBj j
  have hsub : ContDiff ℝ ∞ (fun z : ℝ × ℝ => z.1 - z.2) := contDiff_fst.sub contDiff_snd
  have hwidth (j : ℕ) : ContinuousOn
      (fun q : P × E => iteratedFDeriv ℝ j (fun x => b q.1 x - a q.1 x) q.2)
      (univ ×ˢ U) :=
    continuousOn_iteratedFDeriv_comp hU isOpen_univ
      (fun p => (hb p).prodMk (ha p)) (fun _ => hsub.contDiffOn)
      (fun _ _ _ => mem_univ _) (continuousOn_iteratedFDeriv_prodMk hU hb ha hbj haj)
      (continuousOn_iteratedFDeriv_const isOpen_univ hsub.contDiffOn) j
  have hsmul : ContDiff ℝ ∞ (fun z : ℝ × F => z.1 • z.2) := contDiff_fst.smul contDiff_snd
  have hj := continuousOn_iteratedFDeriv_comp hU isOpen_univ
    (fun p => ((hb p).sub (ha p)).prodMk (hJs p)) (fun _ => hsmul.contDiffOn)
    (fun _ _ _ => mem_univ _)
    (continuousOn_iteratedFDeriv_prodMk hU (fun p => (hb p).sub (ha p)) hJs hwidth hJj)
    (continuousOn_iteratedFDeriv_const isOpen_univ hsmul.contDiffOn) n
  apply hj.congr
  intro q _
  apply congrArg (fun H : E → F => iteratedFDeriv ℝ n H q.2)
  funext x
  exact intervalIntegral_eq_unit_integral (fun t => f q.1 (x, t)) (a q.1 x) (b q.1 x)
