module

public import GenericTypeI.Section10.FastCharts
public import GenericTypeI.Statements.Section09
public import GenericTypeI.Statements.Section11
public import DifferentialGeometry.Topology.StandardModel
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Section 10: closing the fast-chart main chain

This file formalizes the logical assembly of the four fast-chart results of Section 10 of
`paper/generic-type-i.tex` (lines 9064--10793), against the repaired statement layer:

* `lemFastPotentialFamily_of` / `lemFastPotentialFamily_of_metricEstimates` reduce
  `LemFastPotentialFamilyStatement` (`lem:fast-potential-family`, line 9070) to the
  transported chart data (`Sec10PotentialFamilyTransport`), the pointwise potential
  identity, the metric bounds (the shared input `Sec10FastPotentialMetricEstimates`) and
  the scalar bounds;
* `propMaterialWindow_of` reduces `PropMaterialWindowStatement` (`prop:material-window`,
  line 9169) to the metric half `LemFastPotentialFamilyMetricStatement` of the lemma plus
  two isolated analytic inputs: `Sec10MaterialBlockEstimate` (the block propagation of
  Steps 1--3, stated for the undilated chart against the axial-scaled model) and
  `Sec10DilationTransfer` (the general change-of-coordinates lemma from the scaled model
  to the round cylinder), together forming `Sec10MaterialSlabEstimate`; and
  `Sec10MaterialMeasureLocationFor` (the chart-specific terminal-heat-measure location of
  Step 4).  The full lemma is no longer defective after the `s19` repair of
  `modelPotential`; `propMaterialWindow_of_full` records the literal implication from it;
* `propCoherentGrowingCharts_of` proves the per-parameter
  `PropCoherentGrowingChartsStatement` (`prop:coherent-growing-charts`, line 9514) from a
  per-parameter family of structural chart data (each carrying a quotient `q` matching
  `Sec05RestHasCylindricalTangent z q.toCylinderKind`) plus
  `Sec10CoherentMetricVelocityBounds`, `Sec10CoherentQuotientEmbedding`, and
  `Sec10CoherentCenterBounds`; `propCoherentGrowingCharts_of_survivor` records the converse
  logical direction;
* `Sec10Step3GluingData` / `Sec10Step3SimultaneousGluing` record the Step 3
  diagonalization/gluing (`paper:9924--9955`).  `sec10Step3B`, `sec10Step3K` and
  `sec10Step3Sfun` are the explicit thresholds `b_j = exp (2j+4)`, interpolant
  `K(v) = log v` and reparametrization `s(v) = v + log(v)^2`;
  `sec10Step3Sfun_contDiffOn`, `sec10Step3Sfun_strictMonoOn`,
  `sec10Step3Sfun_tendsto` and `sec10Step3Sfun_pow` prove their required properties.
  The gluing data now carries the starting chart family `E`, the thresholds `b` and the
  interval selector `jOfV` in the starting time, and the constructed charts
  `C s = (E (jOfV (v s)) (v s)).dilate (s - v s)`.  `Sec10Step3GluingData.toSurvivor`
  derives the quotient-tube embeddings from the bounded-tube embeddings of `E` through
  `Sec10CylChart.dilate_quotientTubeEmbedding`; the remaining Steps 1--2 material-window
  and join-smoothness inputs are recorded in `hMaterialStep12`, `hC_smooth`, `hC_mat`
  and `hC_vel` and documented as open manuscript steps;
* `thmSurvivorFastCharts_of` reduces `ThmSurvivorFastChartsStatement`
  (`thm:survivor-fast-charts`, line 9826) to `PropCoherentGrowingChartsStatement`, the
  Step 3 gluing input, and two **unproved interface gaps**
  (`Sec10TypeIILimitHasCylindricalTangentGap`,
  `Sec10TypeIILimitSec10RapidEntropyDecayGap`): a Type II pole limit has a quantitative
  cylindrical tangent, and it has two-sided rapid entropy decay.

The statement layer uses `modelPotential` with `log 2` on the product quotient, ties the
pinned quotient `q` of `PropCoherentGrowingChartsStatement` and `SurvivorFastChartConclusion`
directly to the terminal kernel's tangent kind `Sec05RestHasCylindricalTangent`, and requires
late-tube quotient embeddings `Sec10QuotientTubeEmbedding (C s) (s ^ m)`.  Accordingly,
`survivorFastChartConclusion_of_perParameter` (through the Step 3 data) preserves `q`,
`hTan`, `hq`, `C`, and `Sec10QuotientTubeEmbedding` directly without retagging to
`.product`.

The file also proves the exact signature feed of `thm:survivor-fast-charts` into the
repaired `prop:weighted-fast-curvature` (Section 11, line 10804): the metric estimate at
order `5` and the velocity estimate at order `1` come from *two* applications of the
survivor conclusion, with `k = 5` and `k = 2` respectively, and the tube `4 a s^m` is
contained in the survivor tube `s^{m+1}` for large `s`.  `weightedFastCurvature_of_survivor`
composes this hypothesis block with the Section 11 statement, with the exponent `β` chosen
before `m`, `Cc`, `F`, `V`, `Vf` as in the repaired quantifier order.

The formalized unconditional part of the dilation is
`sec10Dilate`--`smoothChartFamily_dilateChart`: the axial dilations
`d_a(p,x) = (p, e^{-a/2} x)`, their compatibility with the deck involutions, their
`mfderiv`, the induced chart precomposition, and the smoothness in `s` of
`s ↦ C ∘ d_{s-v₀}`.  The material-velocity identity for this family is proved
(`isMaterialVelocity_dilateChart`), using the curve derivative
`mfderiv (fun t => sec10Dilate (t-v₀) z) s 1 = modelVelocity (sec10Dilate (s-v₀) z)`.
-/
@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped Manifold ContDiff ENNReal Topology BigOperators

open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

namespace GenericTypeI

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
variable [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M]
variable {T : ℝ} {hT : 0 < T}
variable {K : M → ℝ → M → ℝ → ℝ}

local instance sec10CloseMeasurable : MeasurableSpace M := borel M
local instance sec10CloseBorel : BorelSpace M := ⟨rfl⟩

/-- The axial dilation `d_a(p,x) = (p, e^{-a/2} x)` on the product cylinder, the map
`d_u` of `paper/generic-type-i.tex`, lines 9505--9510 and 9860--9864, now as a
self-map of the manifold `Sec10Cyl` (not only of its model space). -/
def sec10Dilate (a : ℝ) (z : Sec10Cyl) : Sec10Cyl :=
  (z.1, Real.exp (-a / 2) * z.2)

@[simp] theorem sec10Dilate_fst (a : ℝ) (z : Sec10Cyl) : (sec10Dilate a z).1 = z.1 := rfl

@[simp] theorem sec10Dilate_snd (a : ℝ) (z : Sec10Cyl) :
    (sec10Dilate a z).2 = Real.exp (-a / 2) * z.2 := rfl

theorem sec10Dilate_zero (z : Sec10Cyl) : sec10Dilate 0 z = z := by
  ext <;> simp [sec10Dilate]

theorem sec10Dilate_add (a b : ℝ) (z : Sec10Cyl) :
    sec10Dilate (a + b) z = sec10Dilate a (sec10Dilate b z) := by
  ext
  · rfl
  · simp only [sec10Dilate_snd]
    rw [show Real.exp (-(a + b) / 2) = Real.exp (-a / 2) * Real.exp (-b / 2) by
      rw [← Real.exp_add]; congr 1; ring]
    ring

theorem sec10Dilate_contMDiff (a : ℝ) :
    ContMDiff Sec10CylModel Sec10CylModel ∞ (sec10Dilate a) := by
  have h1 : ContMDiff Sec10CylModel (𝓡 2) ∞
      (fun z : Sec10Cyl => z.1) := contMDiff_fst
  have h2 : ContMDiff Sec10CylModel 𝓘(ℝ, ℝ) ∞
      (fun z : Sec10Cyl => Real.exp (-a / 2) * z.2) :=
    contMDiff_const.mul contMDiff_snd
  exact h1.prodMk h2



theorem mfderiv_sec10Dilate_apply (a : ℝ) (z : Sec10Cyl)
    (v : TangentSpace Sec10CylModel z) :
    mfderiv Sec10CylModel Sec10CylModel (sec10Dilate a) z v =
      (v.1, Real.exp (-a / 2) * v.2) := by
  have h1 : HasMFDerivAt Sec10CylModel (𝓡 2) (fun z : Sec10Cyl => z.1) z
      (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) z.1) ℝ) :=
    hasMFDerivAt_fst z
  have h2 : HasMFDerivAt Sec10CylModel 𝓘(ℝ, ℝ)
      (fun z : Sec10Cyl => Real.exp (-a / 2) * z.2) z
      (Real.exp (-a / 2) • ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 2) z.1) ℝ) :=
    (hasMFDerivAt_snd z).const_smul (Real.exp (-a / 2))
  have h := (h1.prodMk h2).mfderiv
  change mfderiv Sec10CylModel Sec10CylModel
    (fun y : Sec10Cyl => (y.1, Real.exp (-a / 2) * y.2)) z v =
      (v.1, Real.exp (-a / 2) * v.2)
  rw [h]
  rfl



theorem sec10Dilate_act (a : ℝ) (q : Sec10CylinderQuotient) (z : Sec10Cyl) :
    sec10Dilate a (q.act z) = q.act (sec10Dilate a z) := by
  cases q <;> ext <;> simp [sec10Dilate, Sec10CylinderQuotient.act]

/-- The global partial equivalence underlying the axial dilation. -/
def sec10DilatePartialEquiv (a : ℝ) : PartialEquiv Sec10Cyl Sec10Cyl where
  toFun := sec10Dilate a
  invFun := sec10Dilate (-a)
  source := Set.univ
  target := Set.univ
  map_source' := by intro x _; exact Set.mem_univ _
  map_target' := by intro x _; exact Set.mem_univ _
  left_inv' := by
    intro x _
    have h := sec10Dilate_add (-a) a x
    simpa [neg_add_cancel, sec10Dilate_zero] using h.symm
  right_inv' := by
    intro x _
    have h := sec10Dilate_add a (-a) x
    simpa [add_neg_cancel, sec10Dilate_zero] using h.symm

/-- The axial dilation as a partial diffeomorphism of the product cylinder. -/
def sec10DilatePartialDiffeomorph (a : ℝ) :
    PartialDiffeomorph Sec10CylModel Sec10CylModel Sec10Cyl Sec10Cyl ∞ where
  toPartialEquiv := sec10DilatePartialEquiv a
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := (sec10Dilate_contMDiff a).contMDiffOn
  contMDiffOn_invFun := (sec10Dilate_contMDiff (-a)).contMDiffOn

theorem sec10Dilate_isLocalDiffeomorph (a : ℝ) :
    IsLocalDiffeomorph Sec10CylModel Sec10CylModel ∞ (sec10Dilate a) :=
  fun x => PartialDiffeomorph.isLocalDiffeomorphAt (I := Sec10CylModel) (J := Sec10CylModel)
    (M := Sec10Cyl) (N := Sec10Cyl) (n := ∞) (sec10DilatePartialDiffeomorph a) (Set.mem_univ x)

/-- Precomposition of a cylindrical chart with the axial dilation `d_a`. -/
def Sec10CylChart.dilate (C : Sec10CylChart M) (a : ℝ) : Sec10CylChart M where
  quotient := C.quotient
  toFun := C.toFun ∘ sec10Dilate a
  smooth := C.smooth.comp (sec10Dilate_contMDiff a)
  localDiff := fun z =>
    IsLocalDiffeomorphAt.comp (K := I3) (P := M) (f := sec10Dilate a) (g := C.toFun) (x := z)
      ((sec10Dilate_isLocalDiffeomorph a) z) (C.localDiff (sec10Dilate a z))
  equivariant := by
    intro z
    change C.toFun (sec10Dilate a (C.quotient.act z)) = C.toFun (sec10Dilate a z)
    rw [sec10Dilate_act]
    exact C.equivariant (sec10Dilate a z)

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M] in
/-- Axial dilation preserves `Sec10QuotientTubeEmbedding`, mapping `tube R` to
`tube (Real.exp (-a / 2) * R)` for `.product`, `.untwisted`, and `.reflected`. -/
theorem Sec10CylChart.dilate_quotientTubeEmbedding (C : Sec10CylChart M) (a R : ℝ) :
    Sec10QuotientTubeEmbedding C (Real.exp (-a / 2) * R) →
      Sec10QuotientTubeEmbedding (C.dilate a) R := by
  intro hEmb p hp q hq
  have hmem : ∀ z ∈ tube R, sec10Dilate a z ∈ tube (Real.exp (-a / 2) * R) := by
    intro z hz
    simp only [tube, Set.mem_ofPred_eq, sec10Dilate_snd] at hz ⊢
    rw [abs_mul, abs_of_pos (Real.exp_pos (-a / 2))]
    exact mul_le_mul_of_nonneg_left hz (Real.exp_pos (-a / 2)).le
  have hp' := hmem p hp
  have hq' := hmem q hq
  change C.toFun (sec10Dilate a p) = C.toFun (sec10Dilate a q) ↔ p = q ∨ p = C.quotient.act q
  rw [hEmb (sec10Dilate a p) hp' (sec10Dilate a q) hq', ← sec10Dilate_act]
  have hinj : Function.Injective (sec10Dilate a) := by
    intro x y hxy
    have hinv := congrArg (sec10Dilate (-a)) hxy
    simpa [← sec10Dilate_add, sec10Dilate_zero] using hinv
  constructor
  · rintro (h | h)
    · exact Or.inl (hinj h)
    · exact Or.inr (hinj h)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M] in
/-- A fixed chart, dilated by `d_{s-v₀}`, is jointly smooth in `(s, z)` on any spacetime set `U`.
This is the Step 5 family `F_s = F ∘ d_{s-v}` of `paper/generic-type-i.tex`, line 9496. -/
theorem smoothChartFamilyOn_dilateChart (C : Sec10CylChart M) (v0 : ℝ)
    (U : Set (ℝ × Sec10Cyl)) :
    SmoothChartFamilyOn (fun s : ℝ => C.dilate (s - v0)) U := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod Sec10CylModel) (𝓡 2) ∞
      (fun p : ℝ × Sec10Cyl => p.2.1) :=
    (contMDiff_fst (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞)).comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := Sec10CylModel) (n := ∞))
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod Sec10CylModel) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Sec10Cyl => Real.exp (-(p.1 - v0) / 2) * p.2.2) := by
    have hexp : ContMDiff (𝓘(ℝ, ℝ).prod Sec10CylModel) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × Sec10Cyl => Real.exp (-(p.1 - v0) / 2)) := by
      have hlin : ContDiff ℝ ∞ (fun s : ℝ => -(s - v0) / 2) :=
        ((contDiff_id.sub contDiff_const).neg).div_const 2
      exact (Real.contDiff_exp.comp hlin).contMDiff.comp
        (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := Sec10CylModel) (n := ∞))
    have hax : ContMDiff (𝓘(ℝ, ℝ).prod Sec10CylModel) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × Sec10Cyl => p.2.2) :=
      (contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞)).comp
        (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := Sec10CylModel) (n := ∞))
    exact hexp.mul hax
  have hmap : ContMDiff (𝓘(ℝ, ℝ).prod Sec10CylModel) Sec10CylModel ∞
      (fun p : ℝ × Sec10Cyl => sec10Dilate (p.1 - v0) p.2) := h1.prodMk h2
  exact (C.smooth.comp hmap).contMDiffOn

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M] in
/-- A fixed chart, dilated by `d_{s-v₀}`, is a smooth family in `s`. -/
theorem smoothChartFamily_dilateChart (C : Sec10CylChart M) (v0 : ℝ) :
    SmoothChartFamily (fun s : ℝ => C.dilate (s - v0)) := by
  intro z
  have hglobal : ContMDiff (𝓘(ℝ, ℝ).prod Sec10CylModel) I3 ∞
      (fun p : ℝ × Sec10Cyl => (C.dilate (p.1 - v0)).toFun p.2) :=
    contMDiffOn_univ.mp (smoothChartFamilyOn_dilateChart C v0 Set.univ)
  exact hglobal.comp (contMDiff_id.prodMk contMDiff_const)


omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M] in
/-- A larger axial tube gives a larger velocity error, because the error is a supremum
over the tube.  This is the velocity analogue of `metricCkError_mono_tube`. -/
theorem velocityCkError_mono_tube
    {Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl}
    {form : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
      (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 1}
    {k : ℕ} {K K' : Set Sec10Cyl} (hK : K ⊆ K') :
    velocityCkError Q form k K ≤ velocityCkError Q form k K' := by
  unfold velocityCkError
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun x => iSup_le fun hx => ?_
  refine le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le x (le_iSup_of_le (hK hx) le_rfl)))

theorem metricCkError_mono_order
    {Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl} {k k' : ℕ} (hkk : k ≤ k')
    {K : Set Sec10Cyl} :
    metricCkError Q k K ≤ metricCkError Q k' K := by
  unfold metricCkError
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun x => iSup_le fun hx => ?_
  have ha' : a ∈ Finset.range (k' + 1) := by
    rw [Finset.mem_range] at ha ⊢
    omega
  exact le_iSup_of_le a (le_iSup_of_le ha' (le_iSup_of_le x (le_iSup_of_le hx le_rfl)))

theorem velocityCkError_mono_order
    {Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl}
    {form : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
      (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 1}
    {k k' : ℕ} (hkk : k ≤ k') {K : Set Sec10Cyl} :
    velocityCkError Q form k K ≤ velocityCkError Q form k' K := by
  unfold velocityCkError
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun x => iSup_le fun hx => ?_
  have ha' : a ∈ Finset.range (k' + 1) := by
    rw [Finset.mem_range] at ha ⊢
    omega
  exact le_iSup_of_le a (le_iSup_of_le ha' (le_iSup_of_le x (le_iSup_of_le hx le_rfl)))

theorem mfderiv_sec10Dilate_modelVelocity (a : ℝ) (z : Sec10Cyl) :
    mfderiv Sec10CylModel Sec10CylModel (sec10Dilate a) z (modelVelocity z) =
      modelVelocity (sec10Dilate a z) := by
  rw [mfderiv_sec10Dilate_apply]
  simp [modelVelocity, sec10Dilate]
  congr 1
  ring

theorem mfderiv_sec10Dilate_curve (v0 s : ℝ) (z : Sec10Cyl) :
    mfderiv 𝓘(ℝ, ℝ) Sec10CylModel (fun t : ℝ => sec10Dilate (t - v0) z) s 1 =
      modelVelocity (sec10Dilate (s - v0) z) := by
  let g2 : ℝ → ℝ := fun t => Real.exp (-(t - v0) / 2) * z.2
  have hlin : HasDerivAt (fun t : ℝ => -(t - v0) / 2) (-(1 / 2)) s := by
    have h1 : HasDerivAt (fun t : ℝ => t - v0) 1 s := (hasDerivAt_id s).sub_const v0
    have h2 : HasDerivAt (fun t : ℝ => -(t - v0)) (-1) s := h1.neg
    have h3 : HasDerivAt (fun t : ℝ => -(t - v0) / 2) (-1 / 2) s := h2.div_const 2
    convert h3 using 1
    ring
  have hderiv : HasDerivAt g2 (-(1 / 2) * Real.exp (-(s - v0) / 2) * z.2) s := by
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(t - v0) / 2))
        (Real.exp (-(s - v0) / 2) * (-(1 / 2))) s := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (-(s - v0) / 2)).comp s hlin
    have hmul := hexp.mul_const z.2
    convert hmul using 1
    ring
  have hMF : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g2 s
      (ContinuousLinearMap.toSpanSingleton ℝ (-(1 / 2) * Real.exp (-(s - v0) / 2) * z.2)) :=
    hderiv.hasFDerivAt.hasMFDerivAt
  have hg2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g2 s 1 =
      -(1 / 2) * Real.exp (-(s - v0) / 2) * z.2 := by
    rw [hMF.mfderiv]
    change (ContinuousLinearMap.toSpanSingleton ℝ
      (-(1 / 2) * Real.exp (-(s - v0) / 2) * z.2 :
        TangentSpace 𝓘(ℝ, ℝ) (g2 s))) (1 : ℝ) = _
    simp
  have hpair : mfderiv 𝓘(ℝ, ℝ) Sec10CylModel
      (fun t : ℝ => (z.1, g2 t)) s =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun _ : ℝ => z.1) s).prod
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g2 s) := by
    rw [mfderiv_prodMk]
    · exact (hasMFDerivAt_const z.1 s).mdifferentiableAt
    · exact hMF.mdifferentiableAt
  change mfderiv 𝓘(ℝ, ℝ) Sec10CylModel (fun t : ℝ => (z.1, g2 t)) s 1 =
      modelVelocity (sec10Dilate (s - v0) z)
  have hR : modelVelocity (sec10Dilate (s - v0) z) =
      ((0 : TangentSpace (𝓡 2) z.1),
        -(1 / 2) * Real.exp (-(s - v0) / 2) * z.2) := by
    simp [modelVelocity, sec10Dilate]
    congr 1
    ring
  rw [hpair, hR]
  change ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun _ : ℝ => z.1) s).prod
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g2 s)) (1 : TangentSpace 𝓘(ℝ, ℝ) s) =
    ((0 : TangentSpace (𝓡 2) z.1),
      -(1 / 2) * Real.exp (-(s - v0) / 2) * z.2)
  rw [ContinuousLinearMap.prod_apply]
  simp only [mfderiv_const, zero_apply, hg2]
  congr 1

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M] in
/-- **The material velocity of a fixed dilated chart is the model velocity.**
For a fixed chart `C` and base log-time `v0`, the family `s ↦ C ∘ d_{s-v0}` has
`(dF_s)^{-1} ∂_s F_s = -(x/2) ∂_x`, the Step 5 velocity identity of
`paper/generic-type-i.tex`, line 9496.  This discharges the material-velocity field
required by `PropMaterialWindowStatement`; it is no longer a hypothesis of the bridge. -/
theorem isMaterialVelocity_dilateChart (C : Sec10CylChart M) (v0 : ℝ) :
    IsMaterialVelocity (fun s => (C.dilate (s - v0)).toFun) (fun _ => modelVelocity) := by
  intro s z
  let F : ℝ → Sec10Cyl → M := fun t => (C.dilate (t - v0)).toFun
  let f : ℝ × Sec10Cyl → M := fun q => F q.1 q.2
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod Sec10CylModel) Sec10CylModel ∞
      (fun q : ℝ × Sec10Cyl => sec10Dilate (q.1 - v0) q.2) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod Sec10CylModel) (𝓡 2) ∞
        (fun q : ℝ × Sec10Cyl => q.2.1) := contMDiff_snd.fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod Sec10CylModel) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × Sec10Cyl => Real.exp (-(q.1 - v0) / 2) * q.2.2) := by
      have hq1 : ContMDiff (𝓘(ℝ, ℝ).prod Sec10CylModel) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × Sec10Cyl => q.1) := contMDiff_fst
      have hlin : ContMDiff (𝓘(ℝ, ℝ).prod Sec10CylModel) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × Sec10Cyl => -(q.1 - v0) / 2) := by
        have h : ContMDiff (𝓘(ℝ, ℝ).prod Sec10CylModel) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × Sec10Cyl => q.1 - v0) := hq1.sub contMDiff_const
        exact h.neg.div_const 2
      have hexp : ContMDiff (𝓘(ℝ, ℝ).prod Sec10CylModel) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × Sec10Cyl => Real.exp (-(q.1 - v0) / 2)) :=
        Real.contDiff_exp.contMDiff.comp hlin
      exact hexp.mul contMDiff_snd.snd
    exact h1.prodMk h2
  have hf_cont : ContMDiff (I := 𝓘(ℝ, ℝ).prod Sec10CylModel) (I' := I3) ∞ f := by
    change ContMDiff (I := 𝓘(ℝ, ℝ).prod Sec10CylModel) (I' := I3) ∞
      (fun q : ℝ × Sec10Cyl => C.toFun (sec10Dilate (q.1 - v0) q.2))
    exact C.smooth.comp hΦ
  have hf_mdiff : MDifferentiableAt (I := 𝓘(ℝ, ℝ).prod Sec10CylModel) (I' := I3) f (s, z) :=
    hf_cont.mdifferentiableAt (by simp)
  let df : ((TangentSpace 𝓘(ℝ, ℝ) s) × (TangentSpace Sec10CylModel z)) →L[ℝ]
      (TangentSpace I3 (f (s, z))) := by
    exact mfderiv (I := 𝓘(ℝ, ℝ).prod Sec10CylModel) (I' := I3) f (s, z)
  let v0t : TangentSpace (𝓘(ℝ, ℝ).prod Sec10CylModel) (s, z) := (0, modelVelocity z)
  let v1t : TangentSpace (𝓘(ℝ, ℝ).prod Sec10CylModel) (s, z) := (1, 0)
  have hcurve_cont : ContMDiff 𝓘(ℝ, ℝ) Sec10CylModel ∞
      (fun t : ℝ => sec10Dilate (t - v0) z) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun _ : ℝ => z.1) := contMDiff_const
    have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun t : ℝ => Real.exp (-(t - v0) / 2) * z.2) := by
      have hexp : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
          (fun t : ℝ => Real.exp (-(t - v0) / 2)) := by
        have hlin : ContDiff ℝ ∞ (fun t : ℝ => -(t - v0) / 2) := by
          have h1 : ContDiff ℝ ∞ (fun t : ℝ => t - v0) := contDiff_id.sub contDiff_const
          exact h1.neg.div_const 2
        exact (Real.contDiff_exp.comp hlin).contMDiff
      exact hexp.mul contMDiff_const
    exact h1.prodMk h2
  have hspatial : mfderiv Sec10CylModel I3 (F s) z (modelVelocity z) =
      mfderiv Sec10CylModel I3 C.toFun (sec10Dilate (s - v0) z)
        (modelVelocity (sec10Dilate (s - v0) z)) := by
    have hd : HasMFDerivAt (I := Sec10CylModel) (I' := Sec10CylModel)
        (sec10Dilate (s - v0)) z
        (mfderiv (I := Sec10CylModel) (I' := Sec10CylModel) (sec10Dilate (s - v0)) z) :=
      ((sec10Dilate_contMDiff (s - v0)).mdifferentiableAt (x := z) (by simp)).hasMFDerivAt
    have hC : HasMFDerivAt (I := Sec10CylModel) (I' := I3) C.toFun (sec10Dilate (s - v0) z)
        (mfderiv (I := Sec10CylModel) (I' := I3) C.toFun (sec10Dilate (s - v0) z)) :=
      (C.smooth.mdifferentiableAt (x := sec10Dilate (s - v0) z) (by simp)).hasMFDerivAt
    have hcomp := HasMFDerivAt.comp z hC hd
    change mfderiv Sec10CylModel I3 (C.toFun ∘ sec10Dilate (s - v0)) z
        (modelVelocity z) = _
    rw [hcomp.mfderiv]
    change mfderiv (I := Sec10CylModel) (I' := I3) C.toFun (sec10Dilate (s - v0) z)
      (mfderiv (I := Sec10CylModel) (I' := Sec10CylModel) (sec10Dilate (s - v0)) z
        (modelVelocity z)) = _
    rw [mfderiv_sec10Dilate_modelVelocity]
  have htime : mfderiv 𝓘(ℝ, ℝ) I3 (fun t : ℝ => F t z) s 1 =
      mfderiv Sec10CylModel I3 C.toFun (sec10Dilate (s - v0) z)
        (modelVelocity (sec10Dilate (s - v0) z)) := by
    have hγ : HasMFDerivAt (I := 𝓘(ℝ, ℝ)) (I' := Sec10CylModel)
        (fun t : ℝ => sec10Dilate (t - v0) z) s
        (mfderiv (I := 𝓘(ℝ, ℝ)) (I' := Sec10CylModel)
          (fun t : ℝ => sec10Dilate (t - v0) z) s) :=
      (hcurve_cont.mdifferentiableAt (x := s) (by simp)).hasMFDerivAt
    have hC : HasMFDerivAt (I := Sec10CylModel) (I' := I3) C.toFun (sec10Dilate (s - v0) z)
        (mfderiv (I := Sec10CylModel) (I' := I3) C.toFun (sec10Dilate (s - v0) z)) :=
      (C.smooth.mdifferentiableAt (x := sec10Dilate (s - v0) z) (by simp)).hasMFDerivAt
    have hcomp := HasMFDerivAt.comp s hC hγ
    change mfderiv 𝓘(ℝ, ℝ) I3
      (C.toFun ∘ fun t : ℝ => sec10Dilate (t - v0) z) s 1 = _
    rw [hcomp.mfderiv]
    change mfderiv (I := Sec10CylModel) (I' := I3) C.toFun (sec10Dilate (s - v0) z)
      (mfderiv (I := 𝓘(ℝ, ℝ)) (I' := Sec10CylModel)
        (fun t : ℝ => sec10Dilate (t - v0) z) s 1) = _
    rw [mfderiv_sec10Dilate_curve]
  have hf_spatial : mfderiv (I := 𝓘(ℝ, ℝ).prod Sec10CylModel) (I' := I3) f (s, z)
      v0t = mfderiv Sec10CylModel I3 (F s) z (modelVelocity z) := by
    rw [mfderiv_prod_eq_add_apply hf_mdiff]
    have hv0 : v0t.1 = (0 : TangentSpace 𝓘(ℝ, ℝ) s) := rfl
    have hv0' : v0t.2 = modelVelocity z := rfl
    rw [hv0, hv0']
    simp [f]
  have hf_time : mfderiv (I := 𝓘(ℝ, ℝ).prod Sec10CylModel) (I' := I3) f (s, z) v1t =
      mfderiv 𝓘(ℝ, ℝ) I3 (fun t : ℝ => F t z) s 1 := by
    rw [mfderiv_prod_eq_add_apply hf_mdiff]
    have hv1 : v1t.1 = (1 : TangentSpace 𝓘(ℝ, ℝ) s) := rfl
    have hv1' : v1t.2 = (0 : TangentSpace Sec10CylModel z) := rfl
    rw [hv1, hv1']
    simp [f]
  have hpartial : mfderiv (I := 𝓘(ℝ, ℝ).prod Sec10CylModel) (I' := I3) f (s, z) v0t =
      mfderiv (I := 𝓘(ℝ, ℝ).prod Sec10CylModel) (I' := I3) f (s, z) v1t := by
    rw [hf_spatial, hf_time, hspatial, htime]
  have hspacetime : mfderiv (𝓘(ℝ, ℝ).prod Sec10CylModel) (𝓘(ℝ, ℝ).prod I3)
      (spacetimeMap F) (s, z) =
      (ContinuousLinearMap.fst ℝ (TangentSpace 𝓘(ℝ, ℝ) s)
        (TangentSpace Sec10CylModel z)).prod df := by
    have hfst : HasMFDerivAt (I := 𝓘(ℝ, ℝ).prod Sec10CylModel) (I' := 𝓘(ℝ, ℝ))
        (fun q : ℝ × Sec10Cyl => q.1) (s, z)
        (ContinuousLinearMap.fst ℝ (TangentSpace 𝓘(ℝ, ℝ) s)
          (TangentSpace Sec10CylModel z)) :=
      hasMFDerivAt_fst (s, z)
    have hsecond : HasMFDerivAt (I := 𝓘(ℝ, ℝ).prod Sec10CylModel) (I' := I3)
        f (s, z) df := by
      simpa [df] using hf_mdiff.hasMFDerivAt
    exact (hfst.prodMk hsecond).mfderiv
  have h1 : mfderiv (𝓘(ℝ, ℝ).prod Sec10CylModel) (𝓘(ℝ, ℝ).prod I3)
      (spacetimeMap F) (s, z) (0, modelVelocity z) =
      ((0 : TangentSpace 𝓘(ℝ, ℝ) s), df (0, modelVelocity z)) := by
    rw [hspacetime]
    change ((ContinuousLinearMap.fst ℝ (TangentSpace 𝓘(ℝ, ℝ) s)
        (TangentSpace Sec10CylModel z)).prod df) (0, modelVelocity z) =
      ((0 : TangentSpace 𝓘(ℝ, ℝ) s), df (0, modelVelocity z))
    rw [ContinuousLinearMap.prod_apply]
    simp
  have h2 : (mfderiv (𝓘(ℝ, ℝ).prod Sec10CylModel) (𝓘(ℝ, ℝ).prod I3)
      (spacetimeMap F) (s, z) (1, 0)).2 = df (1, 0) := by
    rw [hspacetime]
    have hpair_apply : ((ContinuousLinearMap.fst ℝ (TangentSpace 𝓘(ℝ, ℝ) s)
        (TangentSpace Sec10CylModel z)).prod df) (1, 0) =
        ((1 : TangentSpace 𝓘(ℝ, ℝ) s), df (1, 0)) := by
      rw [ContinuousLinearMap.prod_apply]
      simp
    exact congrArg Prod.snd hpair_apply
  rw [h1, h2]
  exact congrArg (fun x => ((0 : TangentSpace 𝓘(ℝ, ℝ) s), x)) hpartial


/-! ## 2. The two analytic inputs isolated from the proof of `prop:material-window` -/

/-- The `C^k` metric error of `Q` against an arbitrary model metric `Q0`, using the
Levi-Civita connection and tensor norms of `Q0`.  This generalizes `metricCkError`, which is
the case `Q0 = cylinderModelMetric`, and is needed to state the block estimate in the
starting units of the proof of `prop:material-window` (where the model is
`e^a dx² + g_S`, not the round cylinder). -/
noncomputable def metricCkErrorAgainst
    (Q Q0 : SmoothRiemannianMetric Sec10CylModel Sec10Cyl) (k : ℕ) (K : Set Sec10Cyl) : ℝ≥0∞ :=
  ⨆ a ∈ Finset.range (k + 1),
    ⨆ x ∈ K, ENNReal.ofReal
      (DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm (I := Sec10CylModel)
        (M := Sec10Cyl) a Q Q0 Q0 x)

/-- `metricCkError` is the special case of `metricCkErrorAgainst` with the round cylinder
model. -/
theorem metricCkError_eq_against (Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl)
    (k : ℕ) (K : Set Sec10Cyl) :
    metricCkError Q k K = metricCkErrorAgainst Q cylinderModelMetric k K := rfl

/-- The axial-scaled round model `e^a dx² + g_S` of the block units in the proof of
`prop:material-window`.  At `a = 0` it is the round cylinder model. -/
noncomputable def sec10AxialScaledModel (c : ℝ) (hc : 0 < c) :
    SmoothRiemannianMetric Sec10CylModel Sec10Cyl :=
  DifferentialGeometry.Geometry.roundTwoSphereShrinkerMetric.prod
    (scaleMetric c hc (DifferentialGeometry.euclideanMetric (E := ℝ)))

/-- The metric half of the conclusion of `lem:fast-potential-family` for a fixed chart
family `C₀`, with the width parameter `A` and the order/decay `k,P` explicit.  This is the
input that the block bootstrap of Steps 1--3 of the proof of `prop:material-window`
consumes. -/
def Sec10FastPotentialMetricEstimates
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (C0 : ℝ → Sec10CylChart M) : Prop :=
  ∀ (A P : ℝ) (k : ℕ), 0 < A → 0 < P →
    ∃ (v0 Cb : ℝ), 0 ≤ Cb ∧ ∀ v ≥ v0,
      metricCkError
        (scaledChartMetric (C0 v) (S.base.metric (T - Real.exp (-v))) v) k
        (tube (Real.sqrt (A * Real.log v) + 2)) ≤ ENNReal.ofReal (Cb * v ^ (-P))

/-- The **metric half** of `lem:fast-potential-family`: the same chart family and
material velocity, but only the metric estimate (not the scalar/potential estimate).  This
is the part of the manuscript's lemma that the proof of `prop:material-window` uses, and
it is the shared input of the two decoupled reductions (`Sec10FastPotentialMetricEstimates`
in this file).  It is retained as a separate predicate so that `propMaterialWindow_of`
does not depend on the scalar half; the `s19` repair of `modelPotential` makes the full
statement consistent with the product model as well
(`sec10ProductModelDensity_perelmanPotential`). -/
def LemFastPotentialFamilyMetricStatement
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K)) : Prop :=
  IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    Sec10HasCylindricalTangent (S := S) (K := K) z →
    Sec10RapidEntropyDecay (S := S) (K := K) z →
    ∃ (C : ℝ → Sec10CylChart M)
      (V : ℝ → (y : Sec10Cyl) → TangentSpace Sec10CylModel y),
      IsMaterialVelocity (fun v : ℝ => (C v).toFun) V ∧
      ∀ (A P : ℝ) (k : ℕ), 0 < A → 0 < P →
        ∃ (v0 Cb : ℝ), 0 ≤ Cb ∧ ∀ v ≥ v0,
          metricCkError
            (scaledChartMetric (C v) (S.base.metric (T - Real.exp (-v))) v) k
            (tube (Real.sqrt (A * Real.log v) + 2)) ≤ ENNReal.ofReal (Cb * v ^ (-P))

/-- The full `lem:fast-potential-family` statement implies its metric half. -/
theorem lemFastPotentialFamilyMetric_of_full
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ)
    (z : TerminalKernel (S := S) (K := K))
    (h : LemFastPotentialFamilyStatement S K z) :
    LemFastPotentialFamilyMetricStatement S K z := by
  intro hClosed hDens hCyl hRapid
  obtain ⟨C, V, _Ff, hMat, _hGrad, _hPotVal, hEst⟩ := h hClosed hDens hCyl hRapid
  refine ⟨C, V, hMat, ?_⟩
  intro A P k hA hP
  obtain ⟨v0, Cb, hCb, hv⟩ := hEst A P k hA hP
  exact ⟨v0, Cb, hCb, fun v hv' => (hv v hv').1⟩

/-- **The block propagation of Steps 1--3 of `prop:material-window`, in the starting
units of the fixed chart `C₀(v₀)`.**

At each time `s` in the window, the scaled pullback `e^s C₀(v₀)^* g_s` is compared with
the axial-scaled model `e^{s-v₀} dx² + g_S` on the tube of radius `e^{-(s-v₀)/2} Sf^m`.
This is exactly the estimate that the block argument produces before the final dilation:
it is *not* the round-cylinder estimate of the target, and it is stated for the undilated
chart.  The width exponent `m`, the decay `N`, the order `k` and the window length `d` are
the target's parameters; the chart family `C₀` is the one supplied by
`lem:fast-potential-family` (through `Sec10FastPotentialMetricEstimates`). -/
def Sec10MaterialBlockEstimate
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (C0 : ℝ → Sec10CylChart M) : Prop :=
  Sec10FastPotentialMetricEstimates S C0 →
  ∀ (m N : ℝ) (k : ℕ) (d : ℝ), 0 < m → 0 < N → 2 ≤ k → 0 < d →
    ∃ (S0 Cb : ℝ), 0 ≤ Cb ∧ ∀ Sf ≥ S0,
      ∃ v0 : ℝ,
        ∀ s ∈ Set.Icc (Sf - d) Sf,
          metricCkErrorAgainst
            (scaledChartMetric (C0 v0) (S.base.metric (T - Real.exp (-s))) s)
            (sec10AxialScaledModel (Real.exp (s - v0)) (Real.exp_pos (s - v0))) k
            (tube (Real.exp (-(s - v0) / 2) * Sf ^ m)) ≤
              ENNReal.ofReal (Cb * Sf ^ (-N))

/-- **The general dilation transfer.**  If the undilated chart `C₀(v₀)` at time `s` is
close to the axial-scaled model on `tube R`, then the dilated chart
`C₀(v₀) ∘ d_{s-v₀}` is close to the round cylinder on `tube (e^{(s-v₀)/2} R)`.  This is a
change-of-coordinates statement: `d_{s-v₀}` is an isometry from the axial-scaled model
`e^{s-v₀} dx² + g_S` to the round model `dx² + g_S` (up to the inverse scaling of the
axial coordinate).  It is separated from the block estimate because it is pure geometry,
not an analytic estimate. -/
def Sec10DilationTransfer
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)) : Prop :=
  ∀ (C0 : ℝ → Sec10CylChart M) (v0 s : ℝ) (k : ℕ) (R ε : ℝ),
    metricCkErrorAgainst
      (scaledChartMetric (C0 v0) (S.base.metric (T - Real.exp (-s))) s)
      (sec10AxialScaledModel (Real.exp (s - v0)) (Real.exp_pos (s - v0))) k
      (tube R) ≤ ENNReal.ofReal ε →
    metricCkError
      (scaledChartMetric ((C0 v0).dilate (s - v0))
        (S.base.metric (T - Real.exp (-s))) s) k
      (tube (Real.exp ((s - v0) / 2) * R)) ≤ ENNReal.ofReal ε

/-- The metric input of `prop:material-window` is the conjunction of the block estimate
and the dilation transfer.  Neither conjunct restates the target metric estimate: the
first is stated for the undilated chart against the axial-scaled model, the second is a
general change-of-coordinates statement. -/
def Sec10MaterialSlabEstimate
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (C0 : ℝ → Sec10CylChart M) : Prop :=
  Sec10MaterialBlockEstimate S C0 ∧ Sec10DilationTransfer S

/-- **The terminal-measure location of Step 4 of `prop:material-window`, for the
specific chart family `C₀`.**

This is chart-specific: `C₀` is fixed, and the statement quantifies only over the constant
`Cb` of the metric bound, not over an arbitrary chart family.  The earlier universal form
(over every `C`, `V`, `Cb`) was false as a consequence of the metric estimate alone: an
axial translate of a chart preserves the round-cylinder metric error but moves the slab
`{|y| ≤ R_d}`.  The fixed `R_d` is returned outside the `∀ Cb, m,N,k,d, Sf` quantifiers,
matching the paper's universal `R_d = 4`. -/
def Sec10MaterialMeasureLocationFor
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (C0 : ℝ → Sec10CylChart M) : Prop :=
  ∃ Rd : ℝ, 0 < Rd ∧
    ∀ (Cb : ℝ), 0 ≤ Cb →
    ∀ (m N : ℝ) (k : ℕ) (d : ℝ), 0 < m → 0 < N → 2 ≤ k → 0 < d →
      ∃ (S0 CbH : ℝ), 0 ≤ CbH ∧ ∀ Sf ≥ S0, ∀ v0 : ℝ,
        (∀ s ∈ Set.Icc (Sf - d) Sf,
          metricCkError
            (scaledChartMetric ((C0 v0).dilate (s - v0))
              (S.base.metric (T - Real.exp (-s))) s)
            k (tube (Sf ^ m)) ≤ ENNReal.ofReal (Cb * Sf ^ (-N))) →
        (∀ s ∈ Set.Icc (Sf - d) Sf,
          (z.measureVal (T - Real.exp (-s)) : Measure M)
            {p : M | ∃ y : Sec10Cyl, |y.2| ≤ Rd ∧ ((C0 v0).dilate (s - v0)).toFun y = p} >
              ENNReal.ofReal (3 / 4)) ∧
        (∀ s ∈ Set.Icc (Sf - d) Sf, ∀ p : M,
          Sec10IsH3CenterAt (S := S) (K := K) z (T - Real.exp (-s)) p →
            ∃ y : Sec10Cyl, |y.2| ≤ Rd ∧
              riemannianEDistOf (I := I3)
                (rescaledFlowMetric (S := S) s) p (((C0 v0).dilate (s - v0)).toFun y) ≤
                  ENNReal.ofReal CbH)

/-- **`prop:material-window` from `lem:fast-potential-family` plus the two isolated
analytic inputs.**

The initial chart family `C₀` and its metric estimates come from
`Sec10FastPotentialMetricEstimates` (the metric half of `lem:fast-potential-family`).
`Sec10MaterialSlabEstimate` is the conjunction of the block estimate
(`Sec10MaterialBlockEstimate`, Steps 1--3, for the undilated chart against the
axial-scaled model) and the dilation transfer (`Sec10DilationTransfer`, Step 5, a general
change of coordinates); the target metric estimate is *derived* from these two, not
assumed.  `Sec10MaterialMeasureLocationFor` is the chart-specific heat-measure location of
Step 4.  The two analytic inputs are where the remaining ingredients (canonical jet
bounds, `KL`, `BamEntropy`, `lem:br-entropy-tail`, the material measure comparison) enter;
they are recorded as unproved gaps in `the project notes`. -/
theorem propMaterialWindow_of
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ)
    (z : TerminalKernel (S := S) (K := K))
    (C0 : ℝ → Sec10CylChart M)
    (hFast : Sec10FastPotentialMetricEstimates S C0)
    (hSlab : Sec10MaterialSlabEstimate S C0)
    (hMeasure : Sec10MaterialMeasureLocationFor S K z C0) :
    PropMaterialWindowStatement S K z := by
  intro hClosed hDens hCyl hRapid
  obtain ⟨Rd, hRd, hMass⟩ := hMeasure
  refine ⟨Rd, hRd, ?_⟩
  intro m N k d hm hN hk hd
  obtain ⟨hBlock, hTransfer⟩ := hSlab
  obtain ⟨S0, Cb, hCb, hSlabAll⟩ := hBlock hFast m N k d hm hN hk hd
  obtain ⟨S0m, CbH, hCbH, hMassAll⟩ := hMass Cb hCb m N k d hm hN hk hd
  refine ⟨max S0 (max S0m 1), max Cb CbH, le_max_of_le_left hCb, ?_⟩
  intro Sf hSf
  have hSf_ge_S0 : S0 ≤ Sf := le_trans (le_max_left S0 (max S0m 1)) hSf
  have hSf_ge_S0m : S0m ≤ Sf :=
    le_trans (le_max_left S0m 1) (le_trans (le_max_right S0 (max S0m 1)) hSf)
  have hSf_ge_one : (1 : ℝ) ≤ Sf :=
    le_trans (le_max_right S0m 1) (le_trans (le_max_right S0 (max S0m 1)) hSf)
  have hSf_pos : 0 < Sf := lt_of_lt_of_le zero_lt_one hSf_ge_one
  obtain ⟨v0, hBlockMetric⟩ := hSlabAll Sf hSf_ge_S0
  let C : ℝ → Sec10CylChart M := fun s => (C0 v0).dilate (s - v0)
  let V : ℝ → (y : Sec10Cyl) → TangentSpace Sec10CylModel y := fun _ => modelVelocity
  have hSmooth : SmoothChartFamily C := smoothChartFamily_dilateChart (C0 v0) v0
  have hMat : IsMaterialVelocity (fun s : ℝ => (C s).toFun) V :=
    isMaterialVelocity_dilateChart (C0 v0) v0
  have htube : ∀ s : ℝ,
      Real.exp ((s - v0) / 2) * (Real.exp (-(s - v0) / 2) * Sf ^ m) = Sf ^ m := by
    intro s
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : (s - v0) / 2 + (-(s - v0) / 2) = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  have hMetric' : ∀ s ∈ Set.Icc (Sf - d) Sf,
      metricCkError (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s)
        k (tube (Sf ^ m)) ≤ ENNReal.ofReal (Cb * Sf ^ (-N)) := by
    intro s hs
    have hb := hBlockMetric s hs
    have ht := hTransfer C0 v0 s k (Real.exp (-(s - v0) / 2) * Sf ^ m)
      (Cb * Sf ^ (-N)) hb
    rw [htube s] at ht
    exact ht
  obtain ⟨hMassBound, hCenter⟩ := hMassAll Sf hSf_ge_S0m v0 hMetric'
  have hCb_le : Cb ≤ max Cb CbH := le_max_left _ _
  have hCbH_le : CbH ≤ max Cb CbH := le_max_right _ _
  have hpow_nonneg : 0 ≤ Sf ^ (-N) := Real.rpow_nonneg hSf_pos.le _
  have hmul : Cb * Sf ^ (-N) ≤ max Cb CbH * Sf ^ (-N) :=
    mul_le_mul_of_nonneg_right hCb_le hpow_nonneg
  refine ⟨C, V, hSmooth, hMat, ?_, ?_, ?_⟩
  · intro s hs
    exact le_trans (hMetric' s hs) (ENNReal.ofReal_le_ofReal hmul)
  · intro s hs
    exact hMassBound s hs
  · intro s hs p hp
    obtain ⟨y, hy, hdist⟩ := hCenter s hs p hp
    exact ⟨y, hy, le_trans hdist (ENNReal.ofReal_le_ofReal hCbH_le)⟩

/-- The chart-specific `propMaterialWindow_of` from the existential metric half of
`lem:fast-potential-family`.  The two bridge arguments are functions of the chart family
`C₀` produced by the lemma; they are applied to that family, not asserted for an arbitrary
chart. -/
theorem propMaterialWindow_of_fastPotential
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ)
    (z : TerminalKernel (S := S) (K := K))
    (hPot : LemFastPotentialFamilyMetricStatement S K z)
    (hSlab : ∀ C0 : ℝ → Sec10CylChart M,
      Sec10FastPotentialMetricEstimates S C0 → Sec10MaterialSlabEstimate S C0)
    (hMeasure : ∀ C0 : ℝ → Sec10CylChart M,
      Sec10MaterialMeasureLocationFor S K z C0) :
    PropMaterialWindowStatement S K z := by
  intro hClosed hDens hCyl hRapid
  obtain ⟨C0, _V, _hMat, hEst⟩ := hPot hClosed hDens hCyl hRapid
  exact propMaterialWindow_of S K z C0 hEst (hSlab C0 hEst) (hMeasure C0)
    hClosed hDens hCyl hRapid

/-- Compatibility form: `propMaterialWindow_of` from the full
`LemFastPotentialFamilyStatement`.  The full statement now has the repaired, quotient-
dependent `modelPotential`; this wrapper records the literal implication, while the main
theorem above uses only the metric half that the proof actually consumes. -/
theorem propMaterialWindow_of_full
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ)
    (z : TerminalKernel (S := S) (K := K))
    (hPot : LemFastPotentialFamilyStatement S K z)
    (hSlab : ∀ C0 : ℝ → Sec10CylChart M,
      Sec10FastPotentialMetricEstimates S C0 → Sec10MaterialSlabEstimate S C0)
    (hMeasure : ∀ C0 : ℝ → Sec10CylChart M,
      Sec10MaterialMeasureLocationFor S K z C0) :
    PropMaterialWindowStatement S K z :=
  propMaterialWindow_of_fastPotential S K z
    (lemFastPotentialFamilyMetric_of_full S K z hPot) hSlab hMeasure

/-! ## 2b. Decoupled proof of `lem:fast-potential-family`

The lemma has two logically different halves: the construction of the transported chart
family and potential (`v ↦ E_v`, `∂_v E_v = -∇f_z ∘ E_v`, and the pointwise potential
identity), and the quantitative `C^k` bounds for the metric and the potential.  The
statements below separate them.  The metric bounds are exactly the input
`Sec10FastPotentialMetricEstimates` already used by `propMaterialWindow_of`, so the two
Section 10 results share one analytic input rather than restating the lemma. -/

/-- The transported chart family of `lem:fast-potential-family`: a chart family `C`, a
material velocity `V`, the material-velocity equation and the gradient-velocity equation
`∂_v E_v = -(∇ f_z) ∘ E_v`.  No estimate is included. -/
structure Sec10PotentialFamilyTransport
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K)) where
  /-- The transported chart family `E_v`. -/
  C : ℝ → Sec10CylChart M
  /-- The material velocity. -/
  V : ℝ → (y : Sec10Cyl) → TangentSpace Sec10CylModel y
  /-- `V` is the material velocity of `C`. -/
  material : IsMaterialVelocity (fun v : ℝ => (C v).toFun) V
  /-- `∂_v E_v = -(∇ f_z) ∘ E_v`. -/
  gradient : IsGradientVelocity (S := S) (K := K) z (fun v : ℝ => (C v).toFun) V

/-- The pointwise potential identity of `lem:fast-potential-family` for one zero-form
`Ff`: `Ff v = E_v^* f_z - \bar f`, with the repaired quotient-dependent model potential. -/
def Sec10PotentialFamilyPotentialEq
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (D : Sec10PotentialFamilyTransport (S := S) (K := K) z)
    (Ff : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
      (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 0) : Prop :=
  ∀ (v : ℝ) (y : Sec10Cyl),
    Ff v y (fun i => Fin.elim0 i) =
      terminalKernelPotential (S := S) (K := K) z (T - Real.exp (-v)) ((D.C v).toFun y) -
        modelPotential (D.C v).quotient y

/-- The metric `C^k` bounds of `lem:fast-potential-family` for one transported chart
family.  This is the same quantitative content as `Sec10FastPotentialMetricEstimates`,
but attached to the transport data so that the potential identity can share the same
charts. -/
def Sec10PotentialFamilyMetricBounds
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (D : Sec10PotentialFamilyTransport (S := S) (K := K) z) : Prop :=
  ∀ (A P : ℝ) (k : ℕ), 0 < A → 0 < P →
    ∃ (v0 Cb : ℝ), 0 ≤ Cb ∧ ∀ v ≥ v0,
      metricCkError
        (scaledChartMetric (D.C v) (S.base.metric (T - Real.exp (-v))) v) k
        (tube (Real.sqrt (A * Real.log v) + 2)) ≤ ENNReal.ofReal (Cb * v ^ (-P))

/-- The scalar `C^k` bounds of `lem:fast-potential-family` for one zero-form `Ff` and the
same transported chart family. -/
def Sec10PotentialFamilyScalarBounds
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (D : Sec10PotentialFamilyTransport (S := S) (K := K) z)
    (Ff : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
      (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 0) : Prop :=
  ∀ (A P : ℝ) (k : ℕ), 0 < A → 0 < P →
    ∃ (v0 Cb : ℝ), 0 ≤ Cb ∧ ∀ v ≥ v0,
      scalarCkError
        (scaledChartMetric (D.C v) (S.base.metric (T - Real.exp (-v))) v)
        (Ff v) k (tube (Real.sqrt (A * Real.log v) + 2)) ≤ ENNReal.ofReal (Cb * v ^ (-P))

/-- The metric half `Sec10FastPotentialMetricEstimates` gives the metric bounds attached
to a transported family with the same underlying chart family. -/
theorem potentialFamilyMetricBounds_of_fastEstimates
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (D : Sec10PotentialFamilyTransport (S := S) (K := K) z)
    (h : Sec10FastPotentialMetricEstimates S D.C) :
    Sec10PotentialFamilyMetricBounds S K z D := by
  intro A P k hA hP
  exact h A P k hA hP

/-- **`lem:fast-potential-family` from its transport data and its two quantitative
bounds.**  The two estimate families are combined by taking the maximum of the onsets and
the constants.  This theorem is the decoupled form of the lemma: the construction and
the two analytic estimates are separate hypotheses, and neither one mentions the other. -/
theorem lemFastPotentialFamily_of
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (D : Sec10PotentialFamilyTransport (S := S) (K := K) z)
    (Ff : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
      (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 0)
    (hPot : Sec10PotentialFamilyPotentialEq S K z D Ff)
    (hMetric : Sec10PotentialFamilyMetricBounds S K z D)
    (hScalar : Sec10PotentialFamilyScalarBounds S K z D Ff) :
    LemFastPotentialFamilyStatement S K z := by
  intro _hClosed _hDens _hCyl _hRapid
  refine ⟨D.C, D.V, Ff, D.material, D.gradient, hPot, ?_⟩
  intro A P k hA hP
  obtain ⟨v0, Cb, hCb, hMetric'⟩ := hMetric A P k hA hP
  obtain ⟨v0', Cb', hCb', hScalar'⟩ := hScalar A P k hA hP
  refine ⟨max (max v0 v0') 1, max Cb Cb', le_max_of_le_left hCb, ?_⟩
  intro v hv
  have hv0 : v0 ≤ v :=
    le_trans (le_max_left v0 v0') (le_trans (le_max_left (max v0 v0') 1) hv)
  have hv0' : v0' ≤ v :=
    le_trans (le_max_right v0 v0') (le_trans (le_max_left (max v0 v0') 1) hv)
  have hv1 : (1 : ℝ) ≤ v := le_trans (le_max_right (max v0 v0') 1) hv
  have hvpos : 0 < v := lt_of_lt_of_le zero_lt_one hv1
  have hpow : 0 ≤ v ^ (-P) := Real.rpow_nonneg hvpos.le _
  refine ⟨le_trans (hMetric' v hv0) (ENNReal.ofReal_le_ofReal ?_),
    le_trans (hScalar' v hv0') (ENNReal.ofReal_le_ofReal ?_)⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left Cb Cb') hpow
  · exact mul_le_mul_of_nonneg_right (le_max_right Cb Cb') hpow

/-- The decoupled lemma with the metric bounds supplied by the shared input
`Sec10FastPotentialMetricEstimates`.  This is the form used by `propMaterialWindow_of`. -/
theorem lemFastPotentialFamily_of_metricEstimates
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (D : Sec10PotentialFamilyTransport (S := S) (K := K) z)
    (Ff : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
      (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 0)
    (hPot : Sec10PotentialFamilyPotentialEq S K z D Ff)
    (hMetric : Sec10FastPotentialMetricEstimates S D.C)
    (hScalar : Sec10PotentialFamilyScalarBounds S K z D Ff) :
    LemFastPotentialFamilyStatement S K z :=
  lemFastPotentialFamily_of S K z D Ff hPot
    (potentialFamilyMetricBounds_of_fastEstimates S K z D hMetric) hScalar

/-! ## 3. `thm:survivor-fast-charts` from `prop:coherent-growing-charts` and the
Section 5/9 interface -/

/-- Witness-preserving form of `survivorFastChartConclusion_of_perParameter`: given one
coherent chart family `q, C, V, Vf` and its simultaneous bounds, directly builds the body
of `SurvivorFastChartConclusion` for the same `q, C, V, Vf`. -/
theorem survivorFastChartWitness_of_coherent
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (q : Sec10CylinderQuotient) (C : ℝ → Sec10CylChart M)
    (V : ℝ → (y : Sec10Cyl) → TangentSpace Sec10CylModel y)
    (Vf : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
      (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 1)
    (hTan : Sec05RestHasCylindricalTangent (S := S) (K := K) (T := T) (hT := hT) z
      q.toCylinderKind)
    (hq : ∀ s : ℝ, (C s).quotient = q)
    (hSmooth : SmoothChartFamily C) (hMat : IsMaterialVelocity (fun v => (C v).toFun) V)
    (hVel : ∀ (s : ℝ) (y : Sec10Cyl) (w : TangentSpace Sec10CylModel y),
      Vf s y (fun _ => w) =
        (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s).inner y
          (V s y - modelVelocity y) w)
    (hAll : ∀ (m N : ℝ) (k : ℕ), 0 < m → 0 < N → 2 ≤ k →
      ∃ (s0 Cb : ℝ), 0 ≤ Cb ∧ ∀ s ≥ s0,
        Sec10QuotientTubeEmbedding (C s) (s ^ m) ∧
        metricCkError
          (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s) k
          (tube (s ^ m)) ≤ ENNReal.ofReal (Cb * s ^ (-N)) ∧
        velocityCkError
          (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s) (Vf s) (k - 1)
          (tube (s ^ m)) ≤ ENNReal.ofReal (Cb * s ^ (-N)) ∧
        (∀ p : M, Sec10IsH3CenterAt (S := S) (K := K) z (T - Real.exp (-s)) p →
          ∃ y : Sec10Cyl, y.2 = 0 ∧
            riemannianEDistOf (I := I3) (rescaledFlowMetric (S := S) s) p
              ((C s).toFun y) ≤ ENNReal.ofReal Cb)) :
    Sec05RestHasCylindricalTangent (S := S) (K := K) (T := T) (hT := hT) z
      q.toCylinderKind ∧
    (∀ s : ℝ, (C s).quotient = q) ∧
    SmoothChartFamily C ∧ IsMaterialVelocity (fun v => (C v).toFun) V ∧
    (∀ (s : ℝ) (y : Sec10Cyl) (w : TangentSpace Sec10CylModel y),
      Vf s y (fun _ => w) =
        (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s).inner y
          (V s y - modelVelocity y) w) ∧
    ∀ (m N : ℝ) (k : ℕ), 0 < m → 0 < N → 2 ≤ k →
      ∃ (s0 Cb : ℝ), 0 ≤ Cb ∧
        (∀ s ≥ s0,
          Sec10QuotientTubeEmbedding (C s) (s ^ m) ∧
          metricCkError
            (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s) k
            (tube (s ^ m)) ≤ ENNReal.ofReal (Cb * s ^ (-N)) ∧
          velocityCkError
            (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s) (Vf s) (k - 1)
            (tube (s ^ m)) ≤ ENNReal.ofReal (Cb * s ^ (-N))) ∧
        (∀ s ≥ s0, ∀ p : M,
          Sec10IsH3CenterAt (S := S) (K := K) z (T - Real.exp (-s)) p →
            ∃ y : Sec10Cyl, y.2 = 0 ∧
              riemannianEDistOf (I := I3) (rescaledFlowMetric (S := S) s) p
                ((C s).toFun y) ≤ ENNReal.ofReal Cb) := by
  refine ⟨hTan, hq, hSmooth, hMat, hVel, ?_⟩
  intro m N k hm hN hk
  obtain ⟨s0, Cb, hCb, hrest⟩ := hAll m N k hm hN hk
  refine ⟨s0, Cb, hCb, ?_, ?_⟩
  · intro s hs
    exact ⟨(hrest s hs).1, (hrest s hs).2.1, (hrest s hs).2.2.1⟩
  · intro s hs p hp
    exact (hrest s hs).2.2.2 p hp

/-! ### Step 3: one simultaneous family for all finite orders -/

/-- The Step 3 rate sequence `K_j = 2j + 4` of `paper/generic-type-i.tex:9925`. -/
def sec10Step3Rate (j : ℕ) : ℝ := 2 * (j : ℝ) + 4

/-- The canonical Step 3 minimum threshold sequence `b_min(j) = exp (2j + 4)`.
Actual Step 3 thresholds `b j` may be enlarged arbitrarily above `sec10Step3B j`
(`paper/generic-type-i.tex:9926--9940`). -/
noncomputable def sec10Step3B (j : ℕ) : ℝ := Real.exp (sec10Step3Rate j)

/-- The canonical global interpolant `K(v) = log v` on the minimal threshold sequence
`sec10Step3B`; for enlarged thresholds `b j ≥ sec10Step3B j`, see `sec10Step3KOf`. -/
noncomputable def sec10Step3K (v : ℝ) : ℝ := Real.log v

/-- The canonical diagonal reparametrization `s(v) = v + log(v)^2`. -/
noncomputable def sec10Step3Sfun (v : ℝ) : ℝ := v + sec10Step3K v * Real.log v

theorem sec10Step3B_zero : 2 ≤ sec10Step3B 0 := by
  unfold sec10Step3B sec10Step3Rate
  have h : (2 : ℝ) ≤ Real.exp 4 := by
    have hTaylor := Real.sum_le_exp_of_nonneg (x := (4 : ℝ)) (by norm_num) 3
    norm_num [Finset.sum_range_succ] at hTaylor ⊢
    linarith
  simpa using h

theorem sec10Step3B_mono (j : ℕ) : sec10Step3B j + 1 ≤ sec10Step3B (j + 1) := by
  unfold sec10Step3B sec10Step3Rate
  have harg : 2 * (j : ℝ) + 4 < 2 * ((j + 1 : ℕ) : ℝ) + 4 := by
    push_cast; linarith
  have hexp : Real.exp (2 * (j : ℝ) + 4) + 1 ≤
      2 * Real.exp (2 * (j : ℝ) + 4) := by
    have h1 : (1 : ℝ) ≤ Real.exp (2 * (j : ℝ) + 4) :=
      Real.one_le_exp (by positivity)
    linarith
  have htwo : 2 * Real.exp (2 * (j : ℝ) + 4) ≤
      Real.exp (2 * ((j + 1 : ℕ) : ℝ) + 4) := by
    calc
      2 * Real.exp (2 * (j : ℝ) + 4) ≤
          Real.exp (2 * (j : ℝ) + 4) * Real.exp 1 := by
        have h2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
        nlinarith [Real.exp_pos (2 * (j : ℝ) + 4)]
      _ = Real.exp (2 * (j : ℝ) + 4 + 1) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (2 * ((j + 1 : ℕ) : ℝ) + 4) := by
        apply Real.exp_le_exp.mpr
        push_cast; linarith
  exact hexp.trans htwo

theorem sec10Step3B_tendsto : Tendsto sec10Step3B atTop atTop := by
  unfold sec10Step3B sec10Step3Rate
  exact Real.tendsto_exp_atTop.comp
    (tendsto_atTop_add_const_right _ 4
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
        tendsto_natCast_atTop_atTop))

theorem sec10Step3B_le (j : ℕ) : sec10Step3B 0 ≤ sec10Step3B j := by
  induction j with
  | zero => exact le_rfl
  | succ k ih => exact le_trans ih (by linarith [sec10Step3B_mono k])

theorem sec10Step3K_bounds (j : ℕ) {v : ℝ}
    (hv : v ∈ Set.Icc (sec10Step3B j) (sec10Step3B (j + 1))) :
    sec10Step3K v ∈ Set.Icc (2 * (j : ℝ) + 4) (2 * ((j : ℝ) + 1) + 4) := by
  constructor
  · unfold sec10Step3K
    have hbpos : 0 < sec10Step3B j := by unfold sec10Step3B sec10Step3Rate; positivity
    have hlog : Real.log (sec10Step3B j) ≤ Real.log v := Real.log_le_log hbpos hv.1
    have hbj : Real.log (sec10Step3B j) = 2 * (j : ℝ) + 4 := by
      unfold sec10Step3B sec10Step3Rate; rw [Real.log_exp]
    rwa [hbj] at hlog
  · unfold sec10Step3K
    have hvpos : 0 < v := lt_of_lt_of_le (by unfold sec10Step3B sec10Step3Rate; positivity) hv.1
    have hlog : Real.log v ≤ Real.log (sec10Step3B (j + 1)) :=
      Real.log_le_log hvpos hv.2
    have hbj : Real.log (sec10Step3B (j + 1)) = 2 * ((j + 1 : ℕ) : ℝ) + 4 := by
      unfold sec10Step3B sec10Step3Rate; rw [Real.log_exp]
    rw [hbj] at hlog
    push_cast at hlog ⊢
    linarith

/-- For any enlarged starting time `v ≥ sec10Step3B j = exp (2j + 4)` and any slope
`0 ≤ K ≤ K_{j+1} = 2(j+1) + 4`, the reparametrized time `s = v + K log v` satisfies
`s ≤ 3 v` and `s^j < v^(j + 2)`.  No upper bound on `v` or on the thresholds `b j` is
required. -/
theorem sec10Step3Sfun_pow_of_bounds (j : ℕ) {v K : ℝ}
    (hv : sec10Step3B j ≤ v) (hKnn : 0 ≤ K) (hK : K ≤ sec10Step3Rate (j + 1)) :
    (v + K * Real.log v) ^ j < v ^ (j + 2) := by
  have hbpos : 0 < sec10Step3B j := by unfold sec10Step3B sec10Step3Rate; positivity
  have hvpos : 0 < v := lt_of_lt_of_le hbpos hv
  have hLge : 2 * (j : ℝ) + 4 ≤ Real.log v := by
    have hlog := Real.log_le_log hbpos hv
    have hbj : Real.log (sec10Step3B j) = 2 * (j : ℝ) + 4 := by
      unfold sec10Step3B sec10Step3Rate; rw [Real.log_exp]
    rwa [hbj] at hlog
  have hLnonneg : 0 ≤ Real.log v := by linarith
  have hK_le_L : K ≤ Real.log v + 2 := by
    unfold sec10Step3Rate at hK
    push_cast at hK
    linarith
  have hTaylor := Real.sum_le_exp_of_nonneg hLnonneg 4
  have hsum : (Finset.sum (Finset.range 4)
      (fun i : ℕ => (Real.log v) ^ i / (Nat.factorial i : ℝ))) =
      1 + Real.log v + (Real.log v) ^ 2 / 2 + (Real.log v) ^ 3 / 6 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hTaylor
  have hTaylor' : 1 + Real.log v + (Real.log v) ^ 2 / 2 + (Real.log v) ^ 3 / 6 ≤ v := by
    simpa [Real.exp_log hvpos] using hTaylor
  have hKL : K * Real.log v ≤ 2 * v := by
    have h1 : K * Real.log v ≤ (Real.log v + 2) * Real.log v :=
      mul_le_mul_of_nonneg_right hK_le_L hLnonneg
    have hcube : 0 ≤ (Real.log v) ^ 3 := pow_nonneg hLnonneg 3
    nlinarith
  have hSle : v + K * Real.log v ≤ 3 * v := by linarith
  have hSpow : (v + K * Real.log v) ^ j ≤ (3 * v) ^ j :=
    pow_le_pow_left₀ (by nlinarith [mul_nonneg hKnn hLnonneg]) hSle j
  have h3v : (3 * v) ^ j = 3 ^ j * v ^ j := by rw [mul_pow]
  have h3j : (3 : ℝ) ^ j < v ^ 2 := by
    have h3e : (3 : ℝ) < Real.exp 2 := by
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [he2]
      nlinarith [Real.exp_one_gt_two]
    rcases j with _ | j
    · have hv1 : (1 : ℝ) < v := by
        have hb1 : (1 : ℝ) < sec10Step3B 0 := by
          linarith [sec10Step3B_zero]
        linarith
      nlinarith [sq_pos_of_pos hvpos, hv1]
    have h1 : (3 : ℝ) ^ (j + 1) < (Real.exp 2) ^ (j + 1) :=
      pow_lt_pow_left₀ h3e (by positivity) (by omega)
    have h2 : (Real.exp 2) ^ (j + 1) = Real.exp (2 * ((j + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h3 : Real.exp (2 * ((j + 1 : ℕ) : ℝ)) ≤ v ^ 2 := by
      have hv2 : v ^ 2 = Real.exp (2 * Real.log v) := by
        calc
          v ^ 2 = (Real.exp (Real.log v)) ^ 2 := by rw [Real.exp_log hvpos]
          _ = Real.exp (2 * Real.log v) := by
            rw [← Real.exp_nat_mul]
            norm_num
      rw [hv2]
      exact Real.exp_le_exp.mpr (by linarith)
    exact h1.trans_le (h2.trans_le h3)
  calc
    (v + K * Real.log v) ^ j ≤ (3 * v) ^ j := hSpow
    _ = 3 ^ j * v ^ j := h3v
    _ < v ^ 2 * v ^ j := mul_lt_mul_of_pos_right h3j (by positivity)
    _ = v ^ (j + 2) := by rw [pow_add]; ring

theorem sec10Step3Sfun_contDiffOn :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞) sec10Step3Sfun (Set.Ioi 0) := by
  unfold sec10Step3Sfun sec10Step3K
  refine contDiffOn_id.add ?_
  have hlog : ContDiffOn ℝ (⊤ : WithTop ℕ∞) Real.log (Set.Ioi 0) :=
    Real.contDiffOn_log.mono (by intro x hx; exact ne_of_gt hx)
  exact hlog.mul hlog

theorem sec10Step3Sfun_strictMonoOn : StrictMonoOn sec10Step3Sfun (Set.Ici (sec10Step3B 0)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (sec10Step3B 0)) ?_ ?_
  · refine sec10Step3Sfun_contDiffOn.continuousOn.mono ?_
    intro x hx
    exact lt_of_lt_of_le (by linarith [sec10Step3B_zero] : (0 : ℝ) < sec10Step3B 0) hx
  · intro v hv
    have hb0v : sec10Step3B 0 < v := by simpa using hv
    have hv1 : 1 < v := by linarith [sec10Step3B_zero]
    have hvpos : 0 < v := by linarith
    have hlog : HasDerivAt Real.log (1 / v) v := by
      simpa [one_div] using Real.hasDerivAt_log (ne_of_gt hvpos)
    have hsq : HasDerivAt (fun y : ℝ => Real.log y * Real.log y)
        (Real.log v * (1 / v) + (1 / v) * Real.log v) v := by
      have h0 := hlog.mul hlog
      convert h0 using 1
      ring
    have hderiv : HasDerivAt (fun y : ℝ => y + Real.log y * Real.log y)
        (1 + (Real.log v * (1 / v) + (1 / v) * Real.log v)) v := by
      have h := (hasDerivAt_id v).add hsq
      convert h using 1
      funext y
      simp [Pi.add_apply]
    have hSfun : sec10Step3Sfun = fun y : ℝ => y + Real.log y * Real.log y := by
      funext y; rfl
    rw [hSfun, hderiv.deriv]
    have hl : 0 < Real.log v := Real.log_pos hv1
    have hinv : 0 < 1 / v := by positivity
    nlinarith [mul_pos hl hinv]

theorem sec10Step3Sfun_tendsto : Tendsto sec10Step3Sfun atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
  change v ≤ sec10Step3Sfun v
  unfold sec10Step3Sfun sec10Step3K
  have hl : 0 ≤ Real.log v := Real.log_nonneg hv
  nlinarith [sq_nonneg (Real.log v)]

theorem sec10Step3Sfun_pow (j : ℕ) {v : ℝ}
    (hv : v ∈ Set.Icc (sec10Step3B j) (sec10Step3B (j + 1))) :
    (sec10Step3Sfun v) ^ j < v ^ (j + 2) := by
  have hvpos : 0 < v := lt_of_lt_of_le (by unfold sec10Step3B; positivity) hv.1
  have hLnonneg : 0 ≤ Real.log v := by
    apply Real.log_nonneg
    exact le_trans (by norm_num : (1 : ℝ) ≤ 2)
      (le_trans sec10Step3B_zero (le_trans (sec10Step3B_le j) hv.1))
  have hTaylor := Real.sum_le_exp_of_nonneg hLnonneg 3
  have hsum : (Finset.sum (Finset.range 3)
      (fun i : ℕ => (Real.log v) ^ i / (Nat.factorial i : ℝ))) =
      1 + Real.log v + (Real.log v) ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hTaylor
  have hTaylor' : 1 + Real.log v + (Real.log v) ^ 2 / 2 ≤ v := by
    simpa [Real.exp_log hvpos] using hTaylor
  have hLsq : (Real.log v) ^ 2 ≤ 2 * v := by nlinarith
  have hSle : sec10Step3Sfun v ≤ 3 * v := by
    unfold sec10Step3Sfun sec10Step3K
    nlinarith
  have hSpow : (sec10Step3Sfun v) ^ j ≤ (3 * v) ^ j := by
    apply pow_le_pow_left₀ (by
      unfold sec10Step3Sfun sec10Step3K
      nlinarith [sq_nonneg (Real.log v), hvpos.le])
    exact hSle
  have h3v : (3 * v) ^ j = 3 ^ j * v ^ j := by rw [mul_pow]
  have h3j : (3 : ℝ) ^ j < v ^ 2 := by
    have h3e : (3 : ℝ) < Real.exp 2 := by
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [he2]
      nlinarith [Real.exp_one_gt_two]
    rcases j with _ | j
    · have hv1 : (1 : ℝ) < v := by
        have hb1 : (1 : ℝ) < sec10Step3B 0 := by
          linarith [sec10Step3B_zero]
        linarith [hv.1]
      nlinarith [sq_pos_of_pos hvpos, hv1]
    have h1 : (3 : ℝ) ^ (j + 1) < (Real.exp 2) ^ (j + 1) :=
      pow_lt_pow_left₀ h3e (by positivity) (by omega)
    have h2 : (Real.exp 2) ^ (j + 1) = Real.exp (2 * ((j + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h3 : Real.exp (2 * ((j + 1 : ℕ) : ℝ)) ≤ v ^ 2 := by
      have hL : (2 * ((j + 1 : ℕ) : ℝ) + 4) ≤ Real.log v := by
        have := (sec10Step3K_bounds (j + 1) hv).1
        simpa [sec10Step3K] using this
      have hv2 : v ^ 2 = Real.exp (2 * Real.log v) := by
        calc
          v ^ 2 = (Real.exp (Real.log v)) ^ 2 := by rw [Real.exp_log hvpos]
          _ = Real.exp (2 * Real.log v) := by
            rw [← Real.exp_nat_mul]
            norm_num
      rw [hv2]
      exact Real.exp_le_exp.mpr (by linarith)
    exact h1.trans_le (h2.trans_le h3)
  calc
    (sec10Step3Sfun v) ^ j ≤ (3 * v) ^ j := hSpow
    _ = 3 ^ j * v ^ j := h3v
    _ < v ^ 2 * v ^ j := by
      exact mul_lt_mul_of_pos_right h3j (by positivity)
    _ = v ^ (j + 2) := by rw [pow_add]; ring

/-- Existence of a threshold index above any starting time `v` when `b → ∞`. -/
theorem sec10Step3_exists_threshold_ge {b : ℕ → ℝ} (hb_tendsto : Tendsto b atTop atTop) (v : ℝ) :
    ∃ n : ℕ, v ≤ b (n + 1) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hb_tendsto.eventually (eventually_ge_atTop v))
  exact ⟨N, hN (N + 1) (Nat.le_succ N)⟩

/-- The interval selector `jOfV` in the starting time `v` for an arbitrary enlarged
threshold sequence `b → ∞`: the least `j` with `v ≤ b (j + 1)`. -/
noncomputable def sec10Step3IndexOf (b : ℕ → ℝ) (hb_tendsto : Tendsto b atTop atTop) (v : ℝ) : ℕ :=
  Nat.find (sec10Step3_exists_threshold_ge hb_tendsto v)

theorem sec10Step3IndexOf_mem {b : ℕ → ℝ} (hb_tendsto : Tendsto b atTop atTop)
    {v : ℝ} (hv : b 0 ≤ v) :
    v ∈ Set.Icc (b (sec10Step3IndexOf b hb_tendsto v))
      (b (sec10Step3IndexOf b hb_tendsto v + 1)) := by
  refine ⟨?_, Nat.find_spec (sec10Step3_exists_threshold_ge hb_tendsto v)⟩
  cases hj : sec10Step3IndexOf b hb_tendsto v with
  | zero => exact hv
  | succ k =>
    have hlt : k < sec10Step3IndexOf b hb_tendsto v := by omega
    have hnot : ¬ v ≤ b (k + 1) := Nat.find_min (sec10Step3_exists_threshold_ge hb_tendsto v) hlt
    linarith

theorem sec10Step3IndexOf_eq_zero_of_le {b : ℕ → ℝ} (hb_tendsto : Tendsto b atTop atTop)
    {v : ℝ} (hv : v ≤ b 1) :
    sec10Step3IndexOf b hb_tendsto v = 0 :=
  Nat.eq_zero_of_le_zero (Nat.find_le (p := fun n => v ≤ b (n + 1)) hv)

theorem sec10Step3IndexOf_eq_of_Ioc {b : ℕ → ℝ} (hb_mono : ∀ j : ℕ, b j + 1 ≤ b (j + 1))
    (hb_tendsto : Tendsto b atTop atTop) (j : ℕ) {v : ℝ}
    (hlo : b j < v) (hhi : v ≤ b (j + 1)) :
    sec10Step3IndexOf b hb_tendsto v = j := by
  have hbm : Monotone b := monotone_nat_of_le_succ fun k => by linarith [hb_mono k]
  apply le_antisymm
  · exact Nat.find_le (p := fun n => v ≤ b (n + 1)) hhi
  · by_contra hlt
    push Not at hlt
    have hsucc : sec10Step3IndexOf b hb_tendsto v + 1 ≤ j := Nat.succ_le_of_lt hlt
    have hspec : v ≤ b (sec10Step3IndexOf b hb_tendsto v + 1) :=
      Nat.find_spec (sec10Step3_exists_threshold_ge hb_tendsto v)
    linarith [hbm hsucc]

/-- The smooth, nondecreasing flat-join interpolant `K(v)` of `paper/generic-type-i.tex:9935--9937`
interpolating from `K_j = 2j + 4` to `K_{j+1} = 2(j+1) + 4` on each interval `[b_j, b_{j+1}]`
for any enlarged threshold sequence `b`. -/
noncomputable def sec10Step3KOf (b : ℕ → ℝ) (hb_tendsto : Tendsto b atTop atTop) (v : ℝ) : ℝ :=
  let j := sec10Step3IndexOf b hb_tendsto v
  sec10Step3Rate j + 2 * Real.smoothTransition ((v - b j) / (b (j + 1) - b j))

theorem sec10Step3KOf_bounds {b : ℕ → ℝ} (hb_tendsto : Tendsto b atTop atTop) (v : ℝ) :
    sec10Step3Rate (sec10Step3IndexOf b hb_tendsto v) ≤ sec10Step3KOf b hb_tendsto v ∧
    sec10Step3KOf b hb_tendsto v ≤ sec10Step3Rate (sec10Step3IndexOf b hb_tendsto v + 1) := by
  unfold sec10Step3KOf sec10Step3Rate
  have h0 := Real.smoothTransition.nonneg
    ((v - b (sec10Step3IndexOf b hb_tendsto v)) /
      (b (sec10Step3IndexOf b hb_tendsto v + 1) - b (sec10Step3IndexOf b hb_tendsto v)))
  have h1 := Real.smoothTransition.le_one
    ((v - b (sec10Step3IndexOf b hb_tendsto v)) /
      (b (sec10Step3IndexOf b hb_tendsto v + 1) - b (sec10Step3IndexOf b hb_tendsto v)))
  push_cast
  constructor <;> linarith

theorem sec10Step3KOf_eq_on_Icc {b : ℕ → ℝ} (hb_mono : ∀ j : ℕ, b j + 1 ≤ b (j + 1))
    (hb_tendsto : Tendsto b atTop atTop) (j : ℕ) {v : ℝ}
    (hv : v ∈ Set.Icc (b j) (b (j + 1))) :
    sec10Step3KOf b hb_tendsto v =
      sec10Step3Rate j + 2 * Real.smoothTransition ((v - b j) / (b (j + 1) - b j)) := by
  rcases eq_or_lt_of_le hv.1 with rfl | hlt
  · rcases j with _ | k
    · have h0 : sec10Step3IndexOf b hb_tendsto (b 0) = 0 :=
        sec10Step3IndexOf_eq_zero_of_le hb_tendsto (by linarith [hb_mono 0])
      simp [sec10Step3KOf, h0]
    · have hk : sec10Step3IndexOf b hb_tendsto (b (k + 1)) = k :=
        sec10Step3IndexOf_eq_of_Ioc hb_mono hb_tendsto k (by linarith [hb_mono k]) le_rfl
      have hpos : 0 < b (k + 1) - b k := by linarith [hb_mono k]
      have hdiv : (b (k + 1) - b k) / (b (k + 1) - b k) = 1 := div_self (ne_of_gt hpos)
      simp only [sec10Step3KOf, hk, hdiv, Real.smoothTransition.one, sub_self, zero_div,
        Real.smoothTransition.zero, mul_one, mul_zero, add_zero, sec10Step3Rate]
      push_cast
      ring
  · have hj : sec10Step3IndexOf b hb_tendsto v = j :=
      sec10Step3IndexOf_eq_of_Ioc hb_mono hb_tendsto j hlt hv.2
    simp [sec10Step3KOf, hj]

theorem sec10Step3KOf_monotoneOn {b : ℕ → ℝ} (hb_mono : ∀ j : ℕ, b j + 1 ≤ b (j + 1))
    (hb_tendsto : Tendsto b atTop atTop) :
    MonotoneOn (sec10Step3KOf b hb_tendsto) (Set.Ici (b 0)) := by
  have hbm : Monotone b := monotone_nat_of_le_succ fun k => by linarith [hb_mono k]
  intro x hx y hy hxy
  set jx := sec10Step3IndexOf b hb_tendsto x
  set jy := sec10Step3IndexOf b hb_tendsto y
  have hmx := sec10Step3IndexOf_mem hb_tendsto hx
  have hmy := sec10Step3IndexOf_mem hb_tendsto hy
  rcases lt_trichotomy jx jy with hlt | heq | hgt
  · have hsucc : jx + 1 ≤ jy := Nat.succ_le_of_lt hlt
    have h1 := (sec10Step3KOf_bounds hb_tendsto x).2
    have h2 := (sec10Step3KOf_bounds hb_tendsto y).1
    have h3 : sec10Step3Rate (jx + 1) ≤ sec10Step3Rate jy := by
      unfold sec10Step3Rate
      have : ((jx + 1 : ℕ) : ℝ) ≤ (jy : ℝ) := by exact_mod_cast hsucc
      linarith
    exact le_trans h1 (le_trans h3 h2)
  · have hmy' : y ∈ Set.Icc (b jx) (b (jx + 1)) := by simpa [heq] using hmy
    rw [sec10Step3KOf_eq_on_Icc hb_mono hb_tendsto jx hmx,
      sec10Step3KOf_eq_on_Icc hb_mono hb_tendsto jx hmy']
    have hpos : 0 < b (jx + 1) - b jx := by linarith [hb_mono jx]
    have hdiv : (x - b jx) / (b (jx + 1) - b jx) ≤ (y - b jx) / (b (jx + 1) - b jx) :=
      div_le_div_of_nonneg_right (by linarith) hpos.le
    have hsm := Real.smoothTransition.monotone hdiv
    linarith
  · have hsucc : jy + 1 ≤ jx := Nat.succ_le_of_lt hgt
    have hyx : y ≤ x := le_trans hmy.2 (le_trans (hbm hsucc) hmx.1)
    have hxyeq : x = y := le_antisymm hxy hyx
    rw [hxyeq]

theorem sec10Step3KOf_contDiffOn {b : ℕ → ℝ} (hb_mono : ∀ j : ℕ, b j + 1 ≤ b (j + 1))
    (hb_tendsto : Tendsto b atTop atTop) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (sec10Step3KOf b hb_tendsto) (Set.Ici (b 0)) := by
  intro x hx
  set j := sec10Step3IndexOf b hb_tendsto x with hj_def
  have hmx := sec10Step3IndexOf_mem hb_tendsto hx
  have hpiece : ∀ k : ℕ,
      ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun w : ℝ => Real.smoothTransition ((w - b k) / (b (k + 1) - b k))) := fun k => by
    have hlin : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w : ℝ => (w - b k) / (b (k + 1) - b k)) :=
      (contDiff_id.sub contDiff_const).div_const _
    exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp hlin
  by_cases hx_eq0 : x = b 0
  · subst hx_eq0
    have hfn : ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun w : ℝ => sec10Step3Rate 0 + 2 * Real.smoothTransition ((w - b 0) / (b 1 - b 0))) :=
      contDiff_const.add (contDiff_const.mul (hpiece 0))
    refine (hfn.contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
    · have hmem : Set.Iio (b 1) ∈ 𝓝 (b 0) := Iio_mem_nhds (by linarith [hb_mono 0])
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with w hw1 hw0
      exact sec10Step3KOf_eq_on_Icc hb_mono hb_tendsto 0 ⟨hw0, hw1.le⟩
    · exact sec10Step3KOf_eq_on_Icc hb_mono hb_tendsto 0 ⟨le_rfl, by linarith [hb_mono 0]⟩
  · have hx_gt0 : b 0 < x := lt_of_le_of_ne hx (Ne.symm hx_eq0)
    by_cases hx_lt : x < b (j + 1)
    · have hx_gt : b j < x := by
        rcases hj : j with _ | k
        · exact hx_gt0
        · have hlt : k < sec10Step3IndexOf b hb_tendsto x := by rw [← hj_def, hj]; omega
          have hnot : ¬ x ≤ b (k + 1) :=
            Nat.find_min (sec10Step3_exists_threshold_ge hb_tendsto x) hlt
          linarith
      have hfn : ContDiff ℝ (∞ : WithTop ℕ∞)
          (fun w : ℝ => sec10Step3Rate j +
            2 * Real.smoothTransition ((w - b j) / (b (j + 1) - b j))) :=
        contDiff_const.add (contDiff_const.mul (hpiece j))
      refine (hfn.contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
      · have hnhds : Set.Ioo (b j) (b (j + 1)) ∈ 𝓝 x := Ioo_mem_nhds hx_gt hx_lt
        filter_upwards [nhdsWithin_le_nhds hnhds] with w hw
        exact sec10Step3KOf_eq_on_Icc hb_mono hb_tendsto j ⟨hw.1.le, hw.2.le⟩
      · exact sec10Step3KOf_eq_on_Icc hb_mono hb_tendsto j hmx
    · have hx_eq : x = b (j + 1) := le_antisymm hmx.2 (le_of_not_gt hx_lt)
      have hfn : ContDiff ℝ (∞ : WithTop ℕ∞)
          (fun w : ℝ => sec10Step3Rate j +
            2 * Real.smoothTransition ((w - b j) / (b (j + 1) - b j)) +
            2 * Real.smoothTransition ((w - b (j + 1)) / (b (j + 2) - b (j + 1)))) :=
        (contDiff_const.add (contDiff_const.mul (hpiece j))).add
          (contDiff_const.mul (hpiece (j + 1)))
      have hagree : ∀ w ∈ Set.Ioo (b j) (b (j + 2)),
          sec10Step3KOf b hb_tendsto w =
            sec10Step3Rate j +
              2 * Real.smoothTransition ((w - b j) / (b (j + 1) - b j)) +
              2 * Real.smoothTransition ((w - b (j + 1)) / (b (j + 2) - b (j + 1))) := by
        intro w hw
        rcases le_or_gt w (b (j + 1)) with hw1 | hw2
        · have hpos2 : 0 < b (j + 2) - b (j + 1) := by linarith [hb_mono (j + 1)]
          have hnonpos : (w - b (j + 1)) / (b (j + 2) - b (j + 1)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) hpos2.le
          rw [sec10Step3KOf_eq_on_Icc hb_mono hb_tendsto j ⟨hw.1.le, hw1⟩,
            Real.smoothTransition.zero_of_nonpos hnonpos]
          ring
        · have hpos1 : 0 < b (j + 1) - b j := by linarith [hb_mono j]
          have hge1 : 1 ≤ (w - b j) / (b (j + 1) - b j) :=
            (one_le_div hpos1).2 (by linarith)
          rw [sec10Step3KOf_eq_on_Icc hb_mono hb_tendsto (j + 1) ⟨hw2.le, hw.2.le⟩,
            Real.smoothTransition.one_of_one_le hge1]
          unfold sec10Step3Rate
          push_cast
          ring
      have hx_mem : x ∈ Set.Ioo (b j) (b (j + 2)) := by
        rw [hx_eq]
        exact ⟨by linarith [hb_mono j], by linarith [hb_mono (j + 1)]⟩
      refine (hfn.contDiffWithinAt).congr_of_eventuallyEq ?_ (hagree x hx_mem)
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hx_mem.1 hx_mem.2)] with w hw
      exact hagree w hw

/-- The diagonal reparametrization `s(v) = v + K(v) log v` associated to an enlarged
threshold sequence `b`. -/
noncomputable def sec10Step3SfunOf (b : ℕ → ℝ) (hb_tendsto : Tendsto b atTop atTop) (v : ℝ) : ℝ :=
  v + sec10Step3KOf b hb_tendsto v * Real.log v

theorem sec10Step3SfunOf_contDiffOn {b : ℕ → ℝ} (hb_mono : ∀ j : ℕ, b j + 1 ≤ b (j + 1))
    (hb_tendsto : Tendsto b atTop atTop) (hb0 : 2 ≤ b 0) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (sec10Step3SfunOf b hb_tendsto) (Set.Ici (b 0)) := by
  unfold sec10Step3SfunOf
  refine contDiffOn_id.add ((sec10Step3KOf_contDiffOn hb_mono hb_tendsto).mul ?_)
  exact Real.contDiffOn_log.mono fun x hx => ne_of_gt (by linarith [Set.mem_Ici.1 hx])

theorem sec10Step3SfunOf_strictMonoOn {b : ℕ → ℝ} (hb_mono : ∀ j : ℕ, b j + 1 ≤ b (j + 1))
    (hb_tendsto : Tendsto b atTop atTop) (hb0 : 2 ≤ b 0) :
    StrictMonoOn (sec10Step3SfunOf b hb_tendsto) (Set.Ici (b 0)) := by
  intro x hx y hy hxy
  unfold sec10Step3SfunOf
  have hx1 : (1 : ℝ) < x := by linarith [Set.mem_Ici.1 hx]
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hxpos hxy.le
  have hKx_pos : 0 ≤ sec10Step3KOf b hb_tendsto x := by
    have h := (sec10Step3KOf_bounds hb_tendsto x).1
    unfold sec10Step3Rate at h
    linarith
  have hK_le : sec10Step3KOf b hb_tendsto x ≤ sec10Step3KOf b hb_tendsto y :=
    sec10Step3KOf_monotoneOn hb_mono hb_tendsto hx hy hxy.le
  have hmul : sec10Step3KOf b hb_tendsto x * Real.log x ≤
      sec10Step3KOf b hb_tendsto y * Real.log y :=
    mul_le_mul hK_le hlog_le hlogx.le (le_trans hKx_pos hK_le)
  linarith

theorem sec10Step3SfunOf_tendsto {b : ℕ → ℝ} (hb_tendsto : Tendsto b atTop atTop) (hb0 : 2 ≤ b 0) :
    Tendsto (sec10Step3SfunOf b hb_tendsto) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (b 0)] with v hv
  change v ≤ sec10Step3SfunOf b hb_tendsto v
  unfold sec10Step3SfunOf
  have hKnn : 0 ≤ sec10Step3KOf b hb_tendsto v := by
    have h := (sec10Step3KOf_bounds hb_tendsto v).1
    unfold sec10Step3Rate at h
    linarith
  have hlog : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
  nlinarith [mul_nonneg hKnn hlog]

/-- The inverse reparametrization `v(s)` on `[s(b_0), ∞)` for any enlarged threshold sequence
`b`. -/
noncomputable def sec10Step3VOf (b : ℕ → ℝ) (hb_tendsto : Tendsto b atTop atTop) (s : ℝ) : ℝ :=
  Function.invFunOn (sec10Step3SfunOf b hb_tendsto) (Set.Ici (b 0)) s

theorem sec10Step3VOf_spec {b : ℕ → ℝ} (hb_mono : ∀ j : ℕ, b j + 1 ≤ b (j + 1))
    (hb_tendsto : Tendsto b atTop atTop) (hb0 : 2 ≤ b 0) :
    ∀ s : ℝ, sec10Step3SfunOf b hb_tendsto (b 0) ≤ s →
      b 0 ≤ sec10Step3VOf b hb_tendsto s ∧
        sec10Step3SfunOf b hb_tendsto (sec10Step3VOf b hb_tendsto s) = s := by
  intro s hs
  have hcont := (sec10Step3SfunOf_contDiffOn hb_mono hb_tendsto hb0).continuousOn
  obtain ⟨y, hy0, hsy⟩ : ∃ y : ℝ, b 0 ≤ y ∧ s ≤ sec10Step3SfunOf b hb_tendsto y := by
    have hev := (sec10Step3SfunOf_tendsto hb_tendsto hb0).eventually (eventually_ge_atTop s)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev
    exact ⟨max M (b 0), le_max_right _ _, hM _ (le_max_left _ _)⟩
  have hmem : s ∈ sec10Step3SfunOf b hb_tendsto '' Set.Icc (b 0) y :=
    intermediate_value_Icc hy0 (hcont.mono fun z hz => hz.1) ⟨hs, hsy⟩
  have hmemIci : s ∈ sec10Step3SfunOf b hb_tendsto '' Set.Ici (b 0) :=
    Set.image_mono (fun z hz => hz.1) hmem
  exact ⟨Function.invFunOn_mem hmemIci, Function.invFunOn_eq hmemIci⟩

theorem sec10Step3VOf_tendsto {b : ℕ → ℝ} (hb_mono : ∀ j : ℕ, b j + 1 ≤ b (j + 1))
    (hb_tendsto : Tendsto b atTop atTop) (hb0 : 2 ≤ b 0) :
    Tendsto (sec10Step3VOf b hb_tendsto) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  set M' := max M (b 0)
  have hM'0 : b 0 ≤ M' := le_max_right _ _
  have hstrict := sec10Step3SfunOf_strictMonoOn hb_mono hb_tendsto hb0
  filter_upwards [eventually_ge_atTop (max (sec10Step3SfunOf b hb_tendsto (b 0))
    (sec10Step3SfunOf b hb_tendsto M'))] with s hs
  have hs0 : sec10Step3SfunOf b hb_tendsto (b 0) ≤ s := le_trans (le_max_left _ _) hs
  have hsM' : sec10Step3SfunOf b hb_tendsto M' ≤ s := le_trans (le_max_right _ _) hs
  obtain ⟨hv0, hvs⟩ := sec10Step3VOf_spec hb_mono hb_tendsto hb0 s hs0
  have hM'_le_v : M' ≤ sec10Step3VOf b hb_tendsto s := by
    by_contra hlt
    push Not at hlt
    have hlt_s := hstrict hv0 hM'0 hlt
    linarith
  exact le_trans (le_max_left _ _) hM'_le_v

/-- Regression/witness for `paper/generic-type-i.tex:9925--9940`: the Step 3 scalar
reparametrization works with an **arbitrarily late onset** `V0 ≤ b 0` (and in particular
`Real.exp 6 < b 1`, directly ruling out any forced `b 1 = Real.exp 6` constraint),
producing a smooth (`C^∞`), nondecreasing interpolant `Kinterp` satisfying
`K_j ≤ Kinterp v ≤ K_{j+1}` on `[b_j, b_{j+1}]`, a smooth strictly increasing `sfun`,
its tail inverse `v`, and the growing tube radius `s^m ≤ exp ((s - v s) / 2)`. -/
theorem sec10Step3ScalarConstruction_arbitrary_onset (V0 : ℝ) :
    ∃ (b : ℕ → ℝ) (jOfV : ℝ → ℕ) (Kinterp sfun v : ℝ → ℝ),
      V0 ≤ b 0 ∧
      Real.exp 6 < b 1 ∧
      2 ≤ b 0 ∧
      (∀ j : ℕ, b j + 1 ≤ b (j + 1)) ∧
      Tendsto b atTop atTop ∧
      (∀ j : ℕ, sec10Step3B j ≤ b j) ∧
      (∀ x : ℝ, b 0 ≤ x → x ∈ Set.Icc (b (jOfV x)) (b (jOfV x + 1))) ∧
      ContDiffOn ℝ (∞ : WithTop ℕ∞) Kinterp (Set.Ici (b 0)) ∧
      MonotoneOn Kinterp (Set.Ici (b 0)) ∧
      (∀ x : ℝ, b 0 ≤ x → sec10Step3Rate (jOfV x) ≤ Kinterp x) ∧
      (∀ x : ℝ, b 0 ≤ x → Kinterp x ≤ sec10Step3Rate (jOfV x + 1)) ∧
      (∀ x : ℝ, b 0 ≤ x → sfun x = x + Kinterp x * Real.log x) ∧
      ContDiffOn ℝ (∞ : WithTop ℕ∞) sfun (Set.Ici (b 0)) ∧
      StrictMonoOn sfun (Set.Ici (b 0)) ∧
      (∀ s : ℝ, sfun (b 0) ≤ s → b 0 ≤ v s ∧ sfun (v s) = s) ∧
      Tendsto v atTop atTop ∧
      (∀ m : ℝ, 0 < m → ∀ᶠ s : ℝ in atTop, s ^ m ≤ Real.exp ((s - v s) / 2)) := by
  let shift : ℝ := max V0 1
  have hshift_pos : 0 < shift := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let b : ℕ → ℝ := fun j => shift + sec10Step3B j
  have hbB : ∀ j : ℕ, sec10Step3B j ≤ b j := fun j => by
    change sec10Step3B j ≤ shift + sec10Step3B j; linarith
  have hb0 : 2 ≤ b 0 := le_trans sec10Step3B_zero (hbB 0)
  have hb_mono : ∀ j : ℕ, b j + 1 ≤ b (j + 1) := fun j => by
    change shift + sec10Step3B j + 1 ≤ shift + sec10Step3B (j + 1)
    linarith [sec10Step3B_mono j]
  have hb_tendsto : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_left atTop shift sec10Step3B_tendsto
  have hV0 : V0 ≤ b 0 := by
    have hB0pos : 0 ≤ sec10Step3B 0 := by unfold sec10Step3B sec10Step3Rate; positivity
    have hV0shift : V0 ≤ shift := le_max_left _ _
    change V0 ≤ shift + sec10Step3B 0
    linarith
  have hb1_gt : Real.exp 6 < b 1 := by
    change Real.exp 6 < shift + Real.exp (2 * (1 : ℕ) + 4)
    have h6 : (2 * ((1 : ℕ) : ℝ) + 4) = 6 := by norm_num
    rw [h6]
    linarith
  let jOfV := sec10Step3IndexOf b hb_tendsto
  let Kinterp := sec10Step3KOf b hb_tendsto
  let sfun := sec10Step3SfunOf b hb_tendsto
  let v := sec10Step3VOf b hb_tendsto
  refine ⟨b, jOfV, Kinterp, sfun, v, hV0, hb1_gt, hb0, hb_mono, hb_tendsto, hbB,
    fun x hx => sec10Step3IndexOf_mem hb_tendsto hx,
    sec10Step3KOf_contDiffOn hb_mono hb_tendsto,
    sec10Step3KOf_monotoneOn hb_mono hb_tendsto,
    fun x _ => (sec10Step3KOf_bounds hb_tendsto x).1,
    fun x _ => (sec10Step3KOf_bounds hb_tendsto x).2,
    fun _ _ => rfl,
    sec10Step3SfunOf_contDiffOn hb_mono hb_tendsto hb0,
    sec10Step3SfunOf_strictMonoOn hb_mono hb_tendsto hb0,
    sec10Step3VOf_spec hb_mono hb_tendsto hb0,
    sec10Step3VOf_tendsto hb_mono hb_tendsto hb0, ?_⟩
  intro m hm
  have hbm : Monotone b := monotone_nat_of_le_succ fun k => by linarith [hb_mono k]
  have hv_tendsto : Tendsto v atTop atTop := sec10Step3VOf_tendsto hb_mono hb_tendsto hb0
  let J : ℕ := Nat.ceil m
  have hJm : m ≤ (J : ℝ) := Nat.le_ceil m
  have hevJ : ∀ᶠ s : ℝ in atTop, J ≤ jOfV (v s) := by
    filter_upwards [hv_tendsto.eventually (eventually_ge_atTop (b 0)),
      hv_tendsto.eventually (eventually_gt_atTop (b J))] with s hb0s hvJs
    by_contra hnot
    have hlt : jOfV (v s) < J := Nat.lt_of_not_ge hnot
    have hle : jOfV (v s) + 1 ≤ J := Nat.succ_le_of_lt hlt
    have hmem := sec10Step3IndexOf_mem hb_tendsto hb0s
    exact not_le_of_gt hvJs (le_trans hmem.2 (hbm hle))
  filter_upwards [hevJ, eventually_ge_atTop (sfun (b 0)), eventually_ge_atTop (1 : ℝ)]
    with s hJs hsfuns hs1
  obtain ⟨hb0s, hsv⟩ := sec10Step3VOf_spec hb_mono hb_tendsto hb0 s hsfuns
  have hmem := sec10Step3IndexOf_mem hb_tendsto hb0s
  have hvgeB : sec10Step3B (jOfV (v s)) ≤ v s := le_trans (hbB (jOfV (v s))) hmem.1
  have hvs_pos : 0 < v s := lt_of_lt_of_le (by linarith) hb0s
  have hlog_nn : 0 ≤ Real.log (v s) := Real.log_nonneg (by linarith)
  have hKlo := (sec10Step3KOf_bounds hb_tendsto (v s)).1
  have hKhi := (sec10Step3KOf_bounds hb_tendsto (v s)).2
  have hKnn : 0 ≤ Kinterp (v s) := by unfold sec10Step3Rate at hKlo; linarith
  have hs_eq : s = v s + Kinterp (v s) * Real.log (v s) := hsv.symm
  have hs_pow : s ^ (jOfV (v s)) < (v s) ^ (jOfV (v s) + 2) := by
    have h := sec10Step3Sfun_pow_of_bounds (jOfV (v s)) hvgeB hKnn hKhi
    rwa [← hs_eq] at h
  have hs_pow_real : s ^ ((jOfV (v s) : ℝ)) < (v s) ^ ((jOfV (v s) : ℝ) + 2) := by
    rw [show (jOfV (v s) : ℝ) + 2 = ((jOfV (v s) + 2 : ℕ) : ℝ) by push_cast; ring]
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact hs_pow
  have hm_le_j : m ≤ (jOfV (v s) : ℝ) := le_trans hJm (by exact_mod_cast hJs)
  have hsm_le : s ^ m ≤ (v s) ^ ((jOfV (v s) : ℝ) + 2) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hs1 hm_le_j) hs_pow_real.le
  have hhalf : ((jOfV (v s) : ℝ) + 2) * Real.log (v s) ≤ (s - v s) / 2 := by
    have hdiff : s - v s = Kinterp (v s) * Real.log (v s) := by linarith
    rw [hdiff]
    have hK2 : 2 * ((jOfV (v s) : ℝ) + 2) ≤ Kinterp (v s) := by
      unfold sec10Step3Rate at hKlo; linarith
    nlinarith [mul_le_mul_of_nonneg_right hK2 hlog_nn]
  calc
    s ^ m ≤ (v s) ^ ((jOfV (v s) : ℝ) + 2) := hsm_le
    _ = Real.exp (((jOfV (v s) : ℝ) + 2) * Real.log (v s)) := by
      rw [Real.rpow_def_of_pos hvs_pos]; ring_nf
    _ ≤ Real.exp ((s - v s) / 2) := Real.exp_le_exp.mpr hhalf

/-- The Step 3 gluing data of `paper/generic-type-i.tex:9860--9955`, with the starting
chart family `E : ℕ → ℝ → Sec10CylChart M` indexed by the finite order `j` and the
starting time `v`, the thresholds `b` in the starting time, and the interval selector
`jOfV : ℝ → ℕ` also in the starting time.  The chart family `C` is *defined* from the
starting charts by the axial dilation of `paper:9866`; there is no equality
`C s = E j s`.  The field `hMaterialStep12` records the open Steps 1--2 material-window
`C^k` pullback/velocity/center bounds of `paper:9870--9923` for the dilated chart on the
`|ax| ≤ 1` tube, and `hC_smooth`, `hC_mat`, `hC_vel` record the join-smoothness and
material-velocity parts of the same construction.  The target quotient-tube embedding and
metric/velocity/center bounds are derived in `toSurvivor`, not stored here. -/
structure Sec10Step3GluingData
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K)) where
  /-- The common quotient of all selected starting charts. -/
  q : Sec10CylinderQuotient
  hTan : Sec05RestHasCylindricalTangent (S := S) (K := K) (T := T) (hT := hT) z
    q.toCylinderKind
  /-- The starting chart family, indexed by the finite order `j` and the starting time. -/
  E : ℕ → ℝ → Sec10CylChart M
  /-- Every starting chart has the common quotient. -/
  hE_q : ∀ (j : ℕ) (v : ℝ), (E j v).quotient = q
  /-- The geometric thresholds in the starting time `v`. -/
  b : ℕ → ℝ
  hb0 : 2 ≤ b 0
  hb_mono : ∀ j : ℕ, b j + 1 ≤ b (j + 1)
  hb_tendsto : Tendsto b atTop atTop
  hbB : ∀ j : ℕ, sec10Step3B j ≤ b j
  /-- The starting charts carry a fixed bounded-tube quotient embedding, the `|ax| ≤ 1`
  condition of `paper:9887`. -/
  hE_emb : ∀ (j : ℕ) (v : ℝ), v ∈ Set.Icc (b j) (b (j + 1)) →
    Sec10QuotientTubeEmbedding (E j v) 1
  /-- The interval selector in the starting time `v`. -/
  jOfV : ℝ → ℕ
  hjV : ∀ v : ℝ, b 0 ≤ v → v ∈ Set.Icc (b (jOfV v)) (b (jOfV v + 1))
  /-- The interpolated slope `K(v)` of `paper/generic-type-i.tex:9925--9938`: on the `j`th
  interval `[b_j, b_{j+1}]` it satisfies the interval bounds `K_j ≤ K(v) ≤ K_{j+1}` with
  `K_j = 2j + 4`.  Using `K_j` (rather than `log v`) as the lower bound permits enlarging
  the thresholds `b_j` arbitrarily as required by `paper:9926--9940`. -/
  Kinterp : ℝ → ℝ
  hK_lower : ∀ v : ℝ, b 0 ≤ v → sec10Step3Rate (jOfV v) ≤ Kinterp v
  hK_upper : ∀ v : ℝ, b 0 ≤ v → Kinterp v ≤ sec10Step3Rate (jOfV v + 1)
  /-- The diagonal reparametrization `s(v) = v + K(v) log v`. -/
  sfun : ℝ → ℝ
  hsfun_eq : ∀ v : ℝ, b 0 ≤ v → sfun v = v + Kinterp v * Real.log v
  /-- The inverse reparametrization on the tail. -/
  v : ℝ → ℝ
  hv_spec : ∀ s : ℝ, sfun (b 0) ≤ s → b 0 ≤ v s ∧ sfun (v s) = s
  hv_tendsto : Tendsto v atTop atTop
  /-- The simultaneous chart family, obtained from `E` by the dilation `d_{s-v(s)}`. -/
  C : ℝ → Sec10CylChart M
  /-- The defining dilation formula for `C` on the tail. -/
  hC_eq : ∀ s : ℝ, sfun (b 0) ≤ s →
    C s = (E (jOfV (v s)) (v s)).dilate (s - v s)
  /-- The quotient of the simultaneous family.  On the tail this follows from
  `hC_eq` and `hE_q`; off the tail it records the chosen extension of `C`. -/
  hCq : ∀ s : ℝ, (C s).quotient = q
  /-- Smoothness of the simultaneous family.  This is part of the open join-smoothness
  step of `paper:9866--9942`; it is not derived from the starting charts here. -/
  hC_smooth : SmoothChartFamily C
  /-- Joint spacetime smoothness of the simultaneous family on an open neighborhood of the
  full Step 3 growing tube `{p | sfun (b 0) ≤ p.1 ∧ p.2 ∈ tube (exp ((p.1 - v p.1) / 2))}`
  (`paper:9517, 9866--9942`). -/
  hC_local_smooth : ∃ U : Set (ℝ × Sec10Cyl), IsOpen U ∧
    {p : ℝ × Sec10Cyl | sfun (b 0) ≤ p.1 ∧
      p.2 ∈ tube (Real.exp ((p.1 - v p.1) / 2))} ⊆ U ∧
    SmoothChartFamilyOn C U
  /-- The material velocity and velocity comparison form of the simultaneous family. -/
  Vc : ℝ → (y : Sec10Cyl) → TangentSpace Sec10CylModel y
  Vfc : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
    (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 1
  hC_mat : IsMaterialVelocity (fun s => (C s).toFun) Vc
  hC_vel : ∀ (s : ℝ) (y : Sec10Cyl) (w : TangentSpace Sec10CylModel y),
    Vfc s y (fun _ => w) =
      (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s).inner y
        (Vc s y - modelVelocity y) w
  /-- The open Steps 1--2 material-window estimates, stated for the dilated starting
  chart `(E j v').dilate (sfun v' - v')` on the `|ax| ≤ 1` tube
  `tube (exp ((sfun v' - v') / 2))`, at order `j + 4` and precision
  `(sfun v')^(-j)`.  This is the manuscript input of `paper:9870--9923`; the mapping from
  it to the simultaneous `C` estimates is proved in `toSurvivor`. -/
  hMaterialStep12 : ∀ (m N : ℝ) (k : ℕ), 0 < m → 0 < N → 2 ≤ k →
    ∃ (J : ℕ) (Cb : ℝ), 0 ≤ Cb ∧
      (∀ j ≥ J, m ≤ (j : ℝ) ∧ N ≤ (j : ℝ) ∧ (k : ℝ) ≤ (j : ℝ) + 4) ∧
      ∀ j ≥ J, ∀ v' ∈ Set.Icc (b j) (b (j + 1)),
        metricCkError
          (scaledChartMetric ((E j v').dilate (sfun v' - v'))
            (S.base.metric (T - Real.exp (-(sfun v')))) (sfun v')) (j + 4)
          (tube (Real.exp ((sfun v' - v') / 2))) ≤
            ENNReal.ofReal (Cb * (sfun v') ^ (-(j : ℝ))) ∧
        velocityCkError
          (scaledChartMetric ((E j v').dilate (sfun v' - v'))
            (S.base.metric (T - Real.exp (-(sfun v')))) (sfun v'))
          (Vfc (sfun v')) (j + 3)
          (tube (Real.exp ((sfun v' - v') / 2))) ≤
            ENNReal.ofReal (Cb * (sfun v') ^ (-(j : ℝ))) ∧
        (∀ p : M, Sec10IsH3CenterAt (S := S) (K := K) z (T - Real.exp (-(sfun v'))) p →
          ∃ y : Sec10Cyl, y.2 = 0 ∧
            riemannianEDistOf (I := I3) (rescaledFlowMetric (S := S) (sfun v')) p
              (((E j v').dilate (sfun v' - v')).toFun y) ≤ ENNReal.ofReal Cb)

namespace Sec10Step3GluingData

variable {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
variable {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}

theorem monotone_b (G : Sec10Step3GluingData S K z) : Monotone G.b :=
  monotone_nat_of_le_succ fun j => by linarith [G.hb_mono j]

/-- The selected interval index tends to infinity along the inverse reparametrization. -/
theorem tendsto_jOfV (G : Sec10Step3GluingData S K z) :
    Tendsto (fun s : ℝ => G.jOfV (G.v s)) atTop atTop := by
  rw [tendsto_atTop]
  intro J
  filter_upwards [G.hv_tendsto.eventually (eventually_ge_atTop (G.b 0)),
    G.hv_tendsto.eventually (eventually_gt_atTop (G.b J))] with s hb0s hvJs
  by_contra hnot
  have hlt : G.jOfV (G.v s) < J := Nat.lt_of_not_ge hnot
  have hle : G.jOfV (G.v s) + 1 ≤ J := Nat.succ_le_of_lt hlt
  have hmem := G.hjV (G.v s) hb0s
  exact not_le_of_gt hvJs (le_trans hmem.2 (monotone_b G hle))

/-- The simultaneous family assembled from the starting charts by dilation.  The final
`SurvivorFastChartConclusion` is *derived* here: the quotient-tube embedding comes from
the bounded-tube embedding `hE_emb` through
`Sec10CylChart.dilate_quotientTubeEmbedding`, and the metric, velocity and center bounds
come from `hMaterialStep12`; no equality `C s = E j s` is used. -/
theorem toSurvivor (G : Sec10Step3GluingData S K z) : SurvivorFastChartConclusion S K z := by
  refine ⟨G.q, G.C, G.Vc, G.Vfc, G.hTan, G.hCq, G.hC_smooth, G.hC_mat, G.hC_vel, ?_⟩
  intro m N k hm hN hk
  obtain ⟨J, Cb, hCb, hSize, hMat⟩ := G.hMaterialStep12 m N k hm hN hk
  have hevJ : ∀ᶠ s : ℝ in atTop, J ≤ G.jOfV (G.v s) :=
    (tendsto_jOfV G).eventually (eventually_ge_atTop J)
  have hev0 : ∀ᶠ s : ℝ in atTop, G.sfun (G.b 0) ≤ s :=
    eventually_ge_atTop _
  have hev1 : ∀ᶠ s : ℝ in atTop, (1 : ℝ) ≤ s := eventually_ge_atTop 1
  obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.1 (hevJ.and (hev0.and hev1))
  have htube_all : ∀ s ≥ s0, s ^ m ≤ Real.exp ((s - G.v s) / 2) := by
    intro s hs
    obtain ⟨hJs, hsfuns, hs1⟩ := hs0 s hs
    have hb0s : G.b 0 ≤ G.v s := (G.hv_spec s hsfuns).1
    have hsv : G.sfun (G.v s) = s := (G.hv_spec s hsfuns).2
    have hmem : G.v s ∈ Set.Icc (G.b (G.jOfV (G.v s))) (G.b (G.jOfV (G.v s) + 1)) :=
      G.hjV (G.v s) hb0s
    have hsize := hSize (G.jOfV (G.v s)) hJs
    have hvs_pos : 0 < G.v s := lt_of_lt_of_le (by linarith [G.hb0]) hb0s
    have hvs_ge_one : (1 : ℝ) ≤ G.v s := by linarith [G.hb0, hb0s]
    have hvgeB : sec10Step3B (G.jOfV (G.v s)) ≤ G.v s :=
      le_trans (G.hbB (G.jOfV (G.v s))) hmem.1
    have hlog_nonneg : 0 ≤ Real.log (G.v s) := Real.log_nonneg hvs_ge_one
    have hK_lower_s : 2 * ((G.jOfV (G.v s) : ℝ) + 2) ≤ G.Kinterp (G.v s) := by
      have h := G.hK_lower (G.v s) hb0s
      unfold sec10Step3Rate at h
      linarith
    have hK_nn : 0 ≤ G.Kinterp (G.v s) := by linarith
    have hK_upper_s : G.Kinterp (G.v s) ≤ sec10Step3Rate (G.jOfV (G.v s) + 1) :=
      G.hK_upper (G.v s) hb0s
    have hdiff : s - G.v s = G.Kinterp (G.v s) * Real.log (G.v s) := by
      have h := G.hsfun_eq (G.v s) hb0s
      rw [hsv] at h
      linarith
    have hhalf : ((G.jOfV (G.v s) : ℝ) + 2) * Real.log (G.v s) ≤ (s - G.v s) / 2 := by
      rw [hdiff]
      have hprod : (2 * ((G.jOfV (G.v s) : ℝ) + 2)) * Real.log (G.v s) ≤
          G.Kinterp (G.v s) * Real.log (G.v s) :=
        mul_le_mul_of_nonneg_right hK_lower_s hlog_nonneg
      nlinarith
    have hexp_le : Real.exp (-(s - G.v s) / 2) ≤
        (G.v s) ^ (-((G.jOfV (G.v s) : ℝ) + 2)) := by
      have hneg : -(s - G.v s) / 2 ≤
          -(((G.jOfV (G.v s) : ℝ) + 2) * Real.log (G.v s)) := by linarith
      calc
        Real.exp (-(s - G.v s) / 2) ≤
            Real.exp (-(((G.jOfV (G.v s) : ℝ) + 2) * Real.log (G.v s))) :=
          Real.exp_le_exp.mpr hneg
        _ = (G.v s) ^ (-((G.jOfV (G.v s) : ℝ) + 2)) := by
          rw [Real.rpow_def_of_pos hvs_pos]
          congr 1
          ring
    have hs_pow : s ^ (G.jOfV (G.v s)) < (G.v s) ^ (G.jOfV (G.v s) + 2) := by
      have hs_eq : s = G.v s + G.Kinterp (G.v s) * Real.log (G.v s) :=
        hsv.symm.trans (G.hsfun_eq (G.v s) hb0s)
      have h := sec10Step3Sfun_pow_of_bounds (G.jOfV (G.v s)) hvgeB hK_nn hK_upper_s
      rwa [← hs_eq] at h
    have hs_pow_real : s ^ ((G.jOfV (G.v s) : ℝ)) <
        (G.v s) ^ ((G.jOfV (G.v s) : ℝ) + 2) := by
      rw [show (G.jOfV (G.v s) : ℝ) + 2 = ((G.jOfV (G.v s) + 2 : ℕ) : ℝ) by
        push_cast; ring]
      rw [Real.rpow_natCast, Real.rpow_natCast]
      exact hs_pow
    have hsm_le : s ^ m ≤ s ^ ((G.jOfV (G.v s) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hs1 hsize.1
    have hsm_le_vs : s ^ m ≤ (G.v s) ^ ((G.jOfV (G.v s) : ℝ) + 2) :=
      le_trans hsm_le (le_of_lt hs_pow_real)
    have hprod : Real.exp (-(s - G.v s) / 2) * s ^ m ≤ 1 := by
      calc
        Real.exp (-(s - G.v s) / 2) * s ^ m ≤
            (G.v s) ^ (-((G.jOfV (G.v s) : ℝ) + 2)) *
              (G.v s) ^ ((G.jOfV (G.v s) : ℝ) + 2) :=
          mul_le_mul hexp_le hsm_le_vs (by positivity) (by positivity)
        _ = 1 := by
          rw [Real.rpow_neg hvs_pos.le]
          exact inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hvs_pos _))
    have hmul := mul_le_mul_of_nonneg_left hprod
      (Real.exp_pos ((s - G.v s) / 2)).le
    have hEq : Real.exp ((s - G.v s) / 2) *
        (Real.exp (-(s - G.v s) / 2) * s ^ m) = s ^ m := by
      rw [← mul_assoc, ← Real.exp_add]
      have hzero : (s - G.v s) / 2 + (-(s - G.v s) / 2) = 0 := by ring
      rw [hzero, Real.exp_zero, one_mul]
    rw [hEq] at hmul
    simpa only [mul_one] using hmul
  obtain ⟨U, hU_open, hU_sub, hU_sm⟩ := G.hC_local_smooth
  refine ⟨s0, Cb, hCb, ⟨U, hU_open, fun p hp => ?_, hU_sm⟩, ?_, ?_⟩
  · obtain ⟨_hJs, hsfuns, _hs1⟩ := hs0 p.1 hp.1
    exact hU_sub ⟨hsfuns, le_trans hp.2 (htube_all p.1 hp.1)⟩
  · intro s hs
    obtain ⟨hJs, hsfuns, hs1⟩ := hs0 s hs
    have hb0s : G.b 0 ≤ G.v s :=
      (G.hv_spec s hsfuns).1
    have hsv : G.sfun (G.v s) = s := (G.hv_spec s hsfuns).2
    have hmem : G.v s ∈ Set.Icc (G.b (G.jOfV (G.v s))) (G.b (G.jOfV (G.v s) + 1)) :=
      G.hjV (G.v s) hb0s
    have hsize := hSize (G.jOfV (G.v s)) hJs
    have hvs_pos : 0 < G.v s := lt_of_lt_of_le (by linarith [G.hb0]) hb0s
    have hvs_ge_one : (1 : ℝ) ≤ G.v s := by linarith [G.hb0, hb0s]
    have hvgeB : sec10Step3B (G.jOfV (G.v s)) ≤ G.v s :=
      le_trans (G.hbB (G.jOfV (G.v s))) hmem.1
    have hlog_nonneg : 0 ≤ Real.log (G.v s) := Real.log_nonneg hvs_ge_one
    have hK_lower_s : 2 * ((G.jOfV (G.v s) : ℝ) + 2) ≤ G.Kinterp (G.v s) := by
      have h := G.hK_lower (G.v s) hb0s
      unfold sec10Step3Rate at h
      linarith
    have hK_nn : 0 ≤ G.Kinterp (G.v s) := by linarith
    have hK_upper_s : G.Kinterp (G.v s) ≤ sec10Step3Rate (G.jOfV (G.v s) + 1) :=
      G.hK_upper (G.v s) hb0s
    have hdiff : s - G.v s = G.Kinterp (G.v s) * Real.log (G.v s) := by
      have h := G.hsfun_eq (G.v s) hb0s
      rw [hsv] at h
      linarith
    have hhalf : ((G.jOfV (G.v s) : ℝ) + 2) * Real.log (G.v s) ≤ (s - G.v s) / 2 := by
      rw [hdiff]
      have hprod : (2 * ((G.jOfV (G.v s) : ℝ) + 2)) * Real.log (G.v s) ≤
          G.Kinterp (G.v s) * Real.log (G.v s) :=
        mul_le_mul_of_nonneg_right hK_lower_s hlog_nonneg
      nlinarith
    have hexp_le : Real.exp (-(s - G.v s) / 2) ≤
        (G.v s) ^ (-((G.jOfV (G.v s) : ℝ) + 2)) := by
      have hneg : -(s - G.v s) / 2 ≤
          -(((G.jOfV (G.v s) : ℝ) + 2) * Real.log (G.v s)) := by linarith
      calc
        Real.exp (-(s - G.v s) / 2) ≤
            Real.exp (-(((G.jOfV (G.v s) : ℝ) + 2) * Real.log (G.v s))) :=
          Real.exp_le_exp.mpr hneg
        _ = (G.v s) ^ (-((G.jOfV (G.v s) : ℝ) + 2)) := by
          rw [Real.rpow_def_of_pos hvs_pos]
          congr 1
          ring
    have hs_pow : s ^ (G.jOfV (G.v s)) < (G.v s) ^ (G.jOfV (G.v s) + 2) := by
      have hs_eq : s = G.v s + G.Kinterp (G.v s) * Real.log (G.v s) :=
        hsv.symm.trans (G.hsfun_eq (G.v s) hb0s)
      have h := sec10Step3Sfun_pow_of_bounds (G.jOfV (G.v s)) hvgeB hK_nn hK_upper_s
      rwa [← hs_eq] at h
    have hs_pow_real : s ^ ((G.jOfV (G.v s) : ℝ)) <
        (G.v s) ^ ((G.jOfV (G.v s) : ℝ) + 2) := by
      rw [show (G.jOfV (G.v s) : ℝ) + 2 = ((G.jOfV (G.v s) + 2 : ℕ) : ℝ) by
        push_cast; ring]
      rw [Real.rpow_natCast, Real.rpow_natCast]
      exact hs_pow
    have hsm_le : s ^ m ≤ s ^ ((G.jOfV (G.v s) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hs1 hsize.1
    have hsm_le_vs : s ^ m ≤ (G.v s) ^ ((G.jOfV (G.v s) : ℝ) + 2) :=
      le_trans hsm_le (le_of_lt hs_pow_real)
    have hprod : Real.exp (-(s - G.v s) / 2) * s ^ m ≤ 1 := by
      calc
        Real.exp (-(s - G.v s) / 2) * s ^ m ≤
            (G.v s) ^ (-((G.jOfV (G.v s) : ℝ) + 2)) *
              (G.v s) ^ ((G.jOfV (G.v s) : ℝ) + 2) :=
          mul_le_mul hexp_le hsm_le_vs (by positivity) (by positivity)
        _ = 1 := by
          rw [Real.rpow_neg hvs_pos.le]
          exact inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hvs_pos _))
    have htube : s ^ m ≤ Real.exp ((s - G.v s) / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hprod
        (Real.exp_pos ((s - G.v s) / 2)).le
      have hEq : Real.exp ((s - G.v s) / 2) *
          (Real.exp (-(s - G.v s) / 2) * s ^ m) = s ^ m := by
        rw [← mul_assoc, ← Real.exp_add]
        have hzero : (s - G.v s) / 2 + (-(s - G.v s) / 2) = 0 := by ring
        rw [hzero, Real.exp_zero, one_mul]
      rw [hEq] at hmul
      simpa only [mul_one] using hmul
    have hEmbSmall : Sec10QuotientTubeEmbedding (G.E (G.jOfV (G.v s)) (G.v s))
        (Real.exp (-(s - G.v s) / 2) * s ^ m) :=
      sec10QuotientTubeEmbedding_mono hprod (G.hE_emb (G.jOfV (G.v s)) (G.v s) hmem)
    have hEmbDilate : Sec10QuotientTubeEmbedding
        ((G.E (G.jOfV (G.v s)) (G.v s)).dilate (s - G.v s)) (s ^ m) :=
      Sec10CylChart.dilate_quotientTubeEmbedding
        (G.E (G.jOfV (G.v s)) (G.v s)) (s - G.v s) (s ^ m) hEmbSmall
    have hCeq : G.C s = (G.E (G.jOfV (G.v s)) (G.v s)).dilate (s - G.v s) :=
      G.hC_eq s hsfuns
    have hEmb : Sec10QuotientTubeEmbedding (G.C s) (s ^ m) := by
      rwa [hCeq]
    have hMet := (hMat (G.jOfV (G.v s)) hJs (G.v s) hmem).1
    have hVel := (hMat (G.jOfV (G.v s)) hJs (G.v s) hmem).2.1
    have hCen := (hMat (G.jOfV (G.v s)) hJs (G.v s) hmem).2.2
    have hMet' : metricCkError
        (scaledChartMetric (G.C s) (S.base.metric (T - Real.exp (-s))) s) (G.jOfV (G.v s) + 4)
        (tube (Real.exp ((s - G.v s) / 2))) ≤
          ENNReal.ofReal (Cb * s ^ (-(G.jOfV (G.v s) : ℝ))) := by
      simpa [hCeq, hsv] using hMet
    have hVel' : velocityCkError
        (scaledChartMetric (G.C s) (S.base.metric (T - Real.exp (-s))) s) (G.Vfc s)
        (G.jOfV (G.v s) + 3) (tube (Real.exp ((s - G.v s) / 2))) ≤
          ENNReal.ofReal (Cb * s ^ (-(G.jOfV (G.v s) : ℝ))) := by
      simpa [hCeq, hsv] using hVel
    have hsub : tube (s ^ m) ⊆ tube (Real.exp ((s - G.v s) / 2)) :=
      fun _ hy => le_trans hy htube
    have hkj : k ≤ G.jOfV (G.v s) + 4 := by exact_mod_cast hsize.2.2
    have hk1 : k - 1 ≤ G.jOfV (G.v s) + 3 := by omega
    have hpow : s ^ (-(G.jOfV (G.v s) : ℝ)) ≤ s ^ (-N) := by
      apply Real.rpow_le_rpow_of_exponent_le hs1
      linarith [hsize.2.1]
    have hmul : Cb * s ^ (-(G.jOfV (G.v s) : ℝ)) ≤ Cb * s ^ (-N) :=
      mul_le_mul_of_nonneg_left hpow hCb
    refine ⟨hEmb, ?_, ?_⟩
    · refine le_trans (metricCkError_mono_tube hsub) ?_
      refine le_trans (metricCkError_mono_order hkj) ?_
      exact le_trans hMet' (ENNReal.ofReal_le_ofReal hmul)
    · refine le_trans (velocityCkError_mono_tube hsub) ?_
      refine le_trans (velocityCkError_mono_order hk1) ?_
      exact le_trans hVel' (ENNReal.ofReal_le_ofReal hmul)
  · intro s hs p hp
    obtain ⟨hJs, hsfuns, _hs1⟩ := hs0 s hs
    have hb0s : G.b 0 ≤ G.v s := (G.hv_spec s hsfuns).1
    have hsv : G.sfun (G.v s) = s := (G.hv_spec s hsfuns).2
    have hmem : G.v s ∈ Set.Icc (G.b (G.jOfV (G.v s))) (G.b (G.jOfV (G.v s) + 1)) :=
      G.hjV (G.v s) hb0s
    have hCen := (hMat (G.jOfV (G.v s)) hJs (G.v s) hmem).2.2
    have hCeq : G.C s = (G.E (G.jOfV (G.v s)) (G.v s)).dilate (s - G.v s) :=
      G.hC_eq s hsfuns
    obtain ⟨y, hy, hd⟩ := hCen p (by simpa [hsv] using hp)
    exact ⟨y, hy, by simpa [hCeq, hsv] using hd⟩

end Sec10Step3GluingData

/-- The Step 3 gluing bridge: it consumes the closed-heat-kernel, density, tangent and
rapid-decay hypotheses (needed to apply the per-parameter coherent-chart proposition) and
then returns the starting families, the thresholds and reparametrization in the starting
time, and the simultaneous charts obtained by dilation.  The fields `hMaterialStep12`
(Steps 1--2 material-window `C^k` pullback/velocity/center bounds for the dilated charts)
and `hC_smooth`/`hC_mat`/`hC_vel` (join smoothness and material velocity) are the open
geometric steps of `paper:9866--9942`; the target quotient embedding and metric/velocity
estimates are derived in `Sec10Step3GluingData.toSurvivor`. -/
def Sec10Step3SimultaneousGluing
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K)) : Prop :=
  IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    Sec10HasCylindricalTangent (S := S) (K := K) z →
    Sec10RapidEntropyDecay (S := S) (K := K) z →
    PropCoherentGrowingChartsStatement S K z →
    Nonempty (Sec10Step3GluingData S K z)

/-- The conclusion form of the same bridge. -/
def Sec10Step3SimultaneousFamily
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K)) : Prop :=
  IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    Sec10HasCylindricalTangent (S := S) (K := K) z →
    Sec10RapidEntropyDecay (S := S) (K := K) z →
    PropCoherentGrowingChartsStatement S K z →
    SurvivorFastChartConclusion S K z

theorem sec10Step3SimultaneousFamily_of_gluing
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (h : Sec10Step3SimultaneousGluing S K z) :
    Sec10Step3SimultaneousFamily S K z :=
  fun hClosed hDens hCyl hRapid hCoh =>
    (h hClosed hDens hCyl hRapid hCoh).elim fun G => G.toSurvivor

/-- `thm:survivor-fast-charts` from the per-parameter coherent-chart proposition and the
Step 3 gluing input.  The closed-kernel, density, tangent and rapid-decay hypotheses are
passed to the gluing bridge; the single family is derived from its per-parameter data. -/
theorem survivorFastChartConclusion_of_perParameter
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (h : PropCoherentGrowingChartsStatement S K z)
    (hClosed : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hDens : HasSmoothDensity (S := S) (K := K) z)
    (hCyl : Sec10HasCylindricalTangent (S := S) (K := K) z)
    (hRapid : Sec10RapidEntropyDecay (S := S) (K := K) z)
    (hStep3 : Sec10Step3SimultaneousGluing S K z) :
    SurvivorFastChartConclusion S K z :=
  (hStep3 hClosed hDens hCyl hRapid h).elim fun G => G.toSurvivor

/-- The structural data of `prop:coherent-growing-charts`: the pinned quotient `q`, one
chart family with constant quotient `q`, its material velocity and its velocity comparison
form.  This is `Sec10CoherentChartData` of `FastCharts.lean` bundled with its witnesses,
with no estimate included. -/
structure Sec10CoherentChartFamily
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)) where
  /-- The pinned cylinder quotient kind. -/
  quotient : Sec10CylinderQuotient
  /-- The coherent chart family `F_s`. -/
  C : ℝ → Sec10CylChart M
  /-- Every chart in the family has the pinned quotient. -/
  quotient_eq : ∀ s : ℝ, (C s).quotient = quotient
  /-- The material velocity. -/
  V : ℝ → (y : Sec10Cyl) → TangentSpace Sec10CylModel y
  /-- The velocity comparison form. -/
  Vf : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
    (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 1
  /-- Smoothness in `s`, the material-velocity equation and the velocity form identity. -/
  data : Sec10CoherentChartData (S := S) C V Vf

/-- The late-tube quotient embedding condition for `prop:coherent-growing-charts`:
every late chart `D.C s` induces a `D.quotient`-quotient embedding on `tube (s ^ m)`. -/
def Sec10CoherentQuotientEmbedding
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (D : Sec10CoherentChartFamily (S := S)) : Prop :=
  ∀ (m N : ℝ) (k : ℕ), 0 < m → 0 < N → 2 ≤ k →
    ∃ s0 : ℝ, ∀ s ≥ s0, Sec10QuotientTubeEmbedding (D.C s) (s ^ m)

/-- The metric and velocity estimate part of `prop:coherent-growing-charts` for one chart
family, with the `H_3`-center bound separated into `Sec10CoherentCenterBounds`. -/
def Sec10CoherentMetricVelocityBounds
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (_z : TerminalKernel (S := S) (K := K))
    (D : Sec10CoherentChartFamily (S := S)) : Prop :=
  ∀ (m N : ℝ) (k : ℕ), 0 < m → 0 < N → 2 ≤ k →
    ∃ (s0 Cb : ℝ), 0 ≤ Cb ∧ ∀ s ≥ s0,
      metricCkError
        (scaledChartMetric (D.C s) (S.base.metric (T - Real.exp (-s))) s) k
        (tube (s ^ m)) ≤ ENNReal.ofReal (Cb * s ^ (-N)) ∧
      velocityCkError
        (scaledChartMetric (D.C s) (S.base.metric (T - Real.exp (-s))) s) (D.Vf s) (k - 1)
        (tube (s ^ m)) ≤ ENNReal.ofReal (Cb * s ^ (-N))

/-- The `H_3`-center estimate part of `prop:coherent-growing-charts` for one chart
family.  This is the measure-location content (Step 4 of `prop:material-window`), kept
separate from the metric/velocity analysis. -/
def Sec10CoherentCenterBounds
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (D : Sec10CoherentChartFamily (S := S)) : Prop :=
  ∀ (m N : ℝ) (k : ℕ), 0 < m → 0 < N → 2 ≤ k →
    ∃ (s0 Cb : ℝ), 0 ≤ Cb ∧ ∀ s ≥ s0, ∀ p : M,
      Sec10IsH3CenterAt (S := S) (K := K) z (T - Real.exp (-s)) p →
        ∃ y : Sec10Cyl, y.2 = 0 ∧
          riemannianEDistOf (I := I3) (rescaledFlowMetric (S := S) s) p
            ((D.C s).toFun y) ≤ ENNReal.ofReal Cb

/-- The local spacetime smoothness condition for `prop:coherent-growing-charts`
(`paper/generic-type-i.tex:9517--9519`): for each `(m, N, k)`, `(s, y) ↦ (D.C s).toFun y` is
jointly smooth on an open neighborhood of the late growing tube
`{(s, y) | s0 ≤ s ∧ |y.2| ≤ s^m}`. -/
def Sec10CoherentLocalSmooth
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (D : Sec10CoherentChartFamily (S := S)) : Prop :=
  ∀ (m N : ℝ) (k : ℕ), 0 < m → 0 < N → 2 ≤ k →
    ∃ (s0 : ℝ) (U : Set (ℝ × Sec10Cyl)), IsOpen U ∧
      {p : ℝ × Sec10Cyl | s0 ≤ p.1 ∧ p.2 ∈ tube (p.1 ^ m)} ⊆ U ∧
      SmoothChartFamilyOn D.C U

/-- The bundled estimate part of `prop:coherent-growing-charts`, in the per-tuple form of
`FastCharts.lean`.  It combines local spacetime smoothness, quotient embeddings, metric/velocity,
and center bounds. -/
def Sec10CoherentChartBounds
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (D : Sec10CoherentChartFamily (S := S)) : Prop :=
  ∀ (m N : ℝ) (k : ℕ),
    Sec10CoherentChartEstimates (S := S) (K := K) z D.C D.Vf m N k

/-- The local smoothness, quotient-embedding, metric/velocity, and center bounds together give
the bundled estimates, taking the maximum of the onsets and constants. -/
theorem coherentChartBounds_of_split
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (D : Sec10CoherentChartFamily (S := S))
    (hLocalSmooth : Sec10CoherentLocalSmooth S D)
    (hEmb : Sec10CoherentQuotientEmbedding S D)
    (hMV : Sec10CoherentMetricVelocityBounds S K z D)
    (hCenter : Sec10CoherentCenterBounds S K z D) :
    Sec10CoherentChartBounds S K z D := by
  intro m N k hm hN hk
  obtain ⟨s0u, U, hU_open, hU_sub, hU_sm⟩ := hLocalSmooth m N k hm hN hk
  obtain ⟨s0e, hEmb'⟩ := hEmb m N k hm hN hk
  obtain ⟨s0, Cb, hCb, hMV'⟩ := hMV m N k hm hN hk
  obtain ⟨s0', Cb', hCb', hCenter'⟩ := hCenter m N k hm hN hk
  let sAll : ℝ := max (max s0 s0') (max s0e (max s0u 1))
  refine ⟨sAll, max Cb Cb', le_max_of_le_left hCb, ⟨U, hU_open, ?_, hU_sm⟩, ?_⟩
  · intro p hp
    have hsu : s0u ≤ p.1 :=
      le_trans (le_max_left s0u 1)
        (le_trans (le_max_right s0e _) (le_trans (le_max_right _ _) hp.1))
    exact hU_sub ⟨hsu, hp.2⟩
  · intro s hs
    have hs0 : s0 ≤ s :=
      le_trans (le_max_left s0 s0') (le_trans (le_max_left _ _) hs)
    have hs0' : s0' ≤ s :=
      le_trans (le_max_right s0 s0') (le_trans (le_max_left _ _) hs)
    have hs0e : s0e ≤ s :=
      le_trans (le_max_left s0e _) (le_trans (le_max_right _ _) hs)
    have hs1 : (1 : ℝ) ≤ s :=
      le_trans (le_max_right s0u 1) (le_trans (le_max_right s0e _) (le_trans (le_max_right _ _) hs))
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    have hpow : 0 ≤ s ^ (-N) := Real.rpow_nonneg hs_pos.le _
    have hCb_le : Cb ≤ max Cb Cb' := le_max_left _ _
    have hCb'_le : Cb' ≤ max Cb Cb' := le_max_right _ _
    refine ⟨hEmb' s hs0e,
      le_trans (hMV' s hs0).1
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCb_le hpow)),
      le_trans (hMV' s hs0).2
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCb_le hpow)), ?_⟩
    intro p hp
    obtain ⟨y, hy, hdist⟩ := hCenter' s hs0' p hp
    exact ⟨y, hy, le_trans hdist (ENNReal.ofReal_le_ofReal hCb'_le)⟩

/-- A per-parameter choice of coherent chart data: one chart family for each tuple
`(m, N, k)`, exactly the quantifier order of the repaired
`PropCoherentGrowingChartsStatement`. -/
abbrev Sec10CoherentFamilyChoice
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)) :=
  ∀ (m N : ℝ) (k : ℕ), 0 < m → 0 < N → 2 ≤ k → Sec10CoherentChartFamily (S := S)

/-- **`prop:coherent-growing-charts` from bundled estimates.**  The structural data are a
per-parameter family `D m N k`; the endpoint tangent witness and bundled estimates are
explicit hypotheses, one for each parameter tuple. -/
theorem propCoherentGrowingCharts_of_bounds
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (D : Sec10CoherentFamilyChoice (S := S))
    (hTan : ∀ (m N : ℝ) (k : ℕ) (hm : 0 < m) (hN : 0 < N) (hk : 2 ≤ k),
      Sec05RestHasCylindricalTangent (S := S) (K := K) (T := T) (hT := hT) z
        (D m N k hm hN hk).quotient.toCylinderKind)
    (hBounds : ∀ (m N : ℝ) (k : ℕ) (hm : 0 < m) (hN : 0 < N) (hk : 2 ≤ k),
      Sec10CoherentChartBounds S K z (D m N k hm hN hk)) :
    PropCoherentGrowingChartsStatement S K z := by
  intro _hClosed _hDens _hCyl _hRapid m N k hm hN hk
  let E := D m N k hm hN hk
  exact ⟨E.quotient, E.C, E.V, E.Vf, hTan m N k hm hN hk, E.quotient_eq,
    E.data.1, E.data.2.1, E.data.2.2, hBounds m N k hm hN hk m N k hm hN hk⟩

/-- **`prop:coherent-growing-charts` from its structural data and its analytic halves.**
The quotient embeddings, metric/velocity bounds, and center bounds are separated from
the endpoint's tangent classification, and are chosen per parameter tuple. -/
theorem propCoherentGrowingCharts_of
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (D : Sec10CoherentFamilyChoice (S := S))
    (hTan : ∀ (m N : ℝ) (k : ℕ) (hm : 0 < m) (hN : 0 < N) (hk : 2 ≤ k),
      Sec05RestHasCylindricalTangent (S := S) (K := K) (T := T) (hT := hT) z
        (D m N k hm hN hk).quotient.toCylinderKind)
    (hLocalSmooth : ∀ (m N : ℝ) (k : ℕ) (hm : 0 < m) (hN : 0 < N) (hk : 2 ≤ k),
      Sec10CoherentLocalSmooth S (D m N k hm hN hk))
    (hEmb : ∀ (m N : ℝ) (k : ℕ) (hm : 0 < m) (hN : 0 < N) (hk : 2 ≤ k),
      Sec10CoherentQuotientEmbedding S (D m N k hm hN hk))
    (hMV : ∀ (m N : ℝ) (k : ℕ) (hm : 0 < m) (hN : 0 < N) (hk : 2 ≤ k),
      Sec10CoherentMetricVelocityBounds S K z (D m N k hm hN hk))
    (hCenter : ∀ (m N : ℝ) (k : ℕ) (hm : 0 < m) (hN : 0 < N) (hk : 2 ≤ k),
      Sec10CoherentCenterBounds S K z (D m N k hm hN hk)) :
    PropCoherentGrowingChartsStatement S K z :=
  propCoherentGrowingCharts_of_bounds S K z D hTan
    (fun m N k hm hN hk =>
      coherentChartBounds_of_split S K z (D m N k hm hN hk)
        (hLocalSmooth m N k hm hN hk) (hEmb m N k hm hN hk)
        (hMV m N k hm hN hk) (hCenter m N k hm hN hk))

/-- A single coherent chart family is the special case of a per-parameter choice that is
constant in `(m, N, k)`. -/
def Sec10CoherentFamilyChoice.const {S : SolutionOn (I := I3) (M := M)
    (RealTimeInterval.closedOpen 0 T hT)} (D : Sec10CoherentChartFamily (S := S)) :
    Sec10CoherentFamilyChoice (S := S) :=
  fun _ _ _ _ _ _ => D

/-- The chart conclusion of `thm:survivor-fast-charts` implies
`prop:coherent-growing-charts` at the same terminal kernel: the survivor conclusion has
the same pinned quotient, tangent witness, chart, velocity, form, local spacetime smoothness,
quotient embeddings, and estimates for every parameter tuple. -/
theorem propCoherentGrowingCharts_of_survivor
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (h : SurvivorFastChartConclusion S K z) :
    PropCoherentGrowingChartsStatement S K z := by
  obtain ⟨q, C, V, Vf, hTan, hq, hSmooth, hMat, hVel, hAll⟩ := h
  intro _hClosed _hDens _hCyl _hRapid m N k hm hN hk
  obtain ⟨s0, Cb, hCb, hLocalSmooth, hEst, hCenter⟩ := hAll m N k hm hN hk
  exact ⟨q, C, V, Vf, hTan, hq, hSmooth, hMat, hVel, s0, Cb, hCb, hLocalSmooth, fun s hs =>
    ⟨(hEst s hs).1, (hEst s hs).2.1, (hEst s hs).2.2, hCenter s hs⟩⟩

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M] in
/-- **Scaled blow-up implies unscaled blow-up.**  `prop:br-qualitative-entry` is stated
with the unscaled hypothesis `|Rm|(p_i,t_i) → ∞` (`HasCurvatureBlowUpPoles`), while
`thm:survivor-fast-charts` assumes the Type II scaled hypothesis
`(T-t_i)|Rm|(p_i,t_i) → ∞`.  Since `0 ≤ T-t_i ≤ 1` eventually, the scaled hypothesis
implies the unscaled one.  This removes one of the interface differences between the
two statements (the remaining ones are maximality of the flow and the
`PoleKernelLimit`-versus-weak-convergence translation). -/
theorem hasCurvatureBlowUpPoles_of_scaled
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    {p : ℕ → M} {t : ℕ → ℝ}
    (ht : ∀ i, t i ∈ Set.Ico 0 T) (htend : Tendsto t atTop (𝓝 T))
    (h : Tendsto (fun i => (T - t i) * riemannNormAt (S.base.metric (t i)) (p i))
      atTop atTop) :
    HasCurvatureBlowUpPoles (S := S) p t := by
  have hzero : Tendsto (fun i => T - t i) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := T)).sub htend
    simpa using h
  have hle_one : ∀ᶠ i in atTop, T - t i ≤ 1 :=
    hzero.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  refine ⟨ht, htend, ?_⟩
  refine tendsto_atTop.2 fun C => ?_
  filter_upwards [h.eventually (eventually_gt_atTop C), hle_one] with i hCi hlei
  have hr_nonneg : 0 ≤ riemannNormAt (S.base.metric (t i)) (p i) := Real.sqrt_nonneg _
  have hmul : (T - t i) * riemannNormAt (S.base.metric (t i)) (p i) ≤
      riemannNormAt (S.base.metric (t i)) (p i) := by
    simpa using mul_le_mul_of_nonneg_right hlei hr_nonneg
  exact le_of_lt (lt_of_lt_of_le hCi hmul)

/-- **Unproved interface gap.**  The Type II limit of pole kernels has a cylindrical
tangent in the quantitative `Sec10HasCylindricalTangent` sense.  This is the content of
`prop:br-qualitative-entry` (manuscript lines 997--1108) after the translation from
Bamler's pointed metric-flow convergence to the chart family used in Section 10; the
paper itself invokes it at the start of the proof of `thm:survivor-fast-charts`
(line 9854).  It is isolated because the statement of `prop:br-qualitative-entry` in
`GenericTypeI/Statements/Section05Rest.lean` uses the metric-flow-pair vocabulary,
not the chart vocabulary. -/
def Sec10TypeIILimitHasCylindricalTangentGap
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) : Prop :=
  ∀ (p : ℕ → M) (t : ℕ → ℝ), (∀ i, t i ∈ Set.Ico 0 T) →
    Tendsto t atTop (𝓝 T) →
    Tendsto (fun i => (T - t i) * rmNormAt (S.base.metric (t i)) (p i)) atTop atTop →
    ∀ z : TerminalKernel (S := S) (K := K),
      HasSmoothDensity (S := S) (K := K) z →
      PoleKernelLimit (S := S) (K := K) z p t →
        Sec10HasCylindricalTangent (S := S) (K := K) z

/-- **Unproved interface gap.**  The Type II limit of pole kernels has rapid entropy
decay, in the two-sided `Sec10RapidEntropyDecay` sense.  This is the "In particular" of
`cor:nonrapid-fixed-test` (manuscript lines 8928--8936), proved by contradiction in
the last paragraph of the corollary's proof.  It is isolated because the Lean statement
of `cor:nonrapid-fixed-test` in `GenericTypeI/Statements/Section09.lean:972` guards its
rapid-decay conclusion by `FailsRapidEntropyDecay`; see `the project notes` for the exact
translation issue and the case split that uses the guard. -/
def Sec10TypeIILimitSec10RapidEntropyDecayGap
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) : Prop :=
  ∀ (p : ℕ → M) (t : ℕ → ℝ), (∀ i, t i ∈ Set.Ico 0 T) →
    Tendsto t atTop (𝓝 T) →
    Tendsto (fun i => (T - t i) * rmNormAt (S.base.metric (t i)) (p i)) atTop atTop →
    ∀ z : TerminalKernel (S := S) (K := K),
      HasSmoothDensity (S := S) (K := K) z →
      PoleKernelLimit (S := S) (K := K) z p t →
        Sec10RapidEntropyDecay (S := S) (K := K) z

/-- **`thm:survivor-fast-charts` from `prop:coherent-growing-charts` and Step 3.**

The first clause is the Type II pole case: `Sec10TypeIILimitHasCylindricalTangentGap` and
`Sec10TypeIILimitSec10RapidEntropyDecayGap` supply the two hypotheses of the per-parameter
coherent-chart proposition.  The simultaneous family for all finite orders is supplied by
`hStep3` (the diagonalization/gluing of `paper:9924--9955`), not extracted from the
per-parameter proposition.  The second clause is immediate from `IsFastEndpoint`, which
is by definition the conjunction of a cylindrical tangent and rapid entropy decay. -/
theorem thmSurvivorFastCharts_of
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ)
    (hCoherent : ∀ z : TerminalKernel (S := S) (K := K),
      PropCoherentGrowingChartsStatement S K z)
    (hStep3 : ∀ z : TerminalKernel (S := S) (K := K),
      Sec10Step3SimultaneousGluing S K z)
    (hCyl : Sec10TypeIILimitHasCylindricalTangentGap S K)
    (hRapid : Sec10TypeIILimitSec10RapidEntropyDecayGap S K) :
    ThmSurvivorFastChartsStatement S K := by
  intro hClosed
  constructor
  · intro p t ht htend hcurv z hDens hPole
    exact survivorFastChartConclusion_of_perParameter S K z (hCoherent z)
      hClosed hDens (hCyl p t ht htend hcurv z hDens hPole)
      (hRapid p t ht htend hcurv z hDens hPole) (hStep3 z)
  · intro z hDens hFast
    exact survivorFastChartConclusion_of_perParameter S K z (hCoherent z)
      hClosed hDens hFast.1 hFast.2 (hStep3 z)


/-! ## 4. The exact signature feeds Section 11 -/

/-- **`thm:survivor-fast-charts` supplies the hypothesis block of
`prop:weighted-fast-curvature`.**

`PropWeightedFastCurvatureStatement` (Section 11, line 10804) asks for a chart family
`F`, a material velocity `V`, a velocity form `Vf`, a constant `Cc > 0`, and eventually
the two bounds
`metricCkError … 5 (tube (4 a s^m)) ≤ Cc s^{-30}` and
`velocityCkError … 1 (tube (4 a s^m)) ≤ Cc s^{-30}`
with `a > 0`, `m > 1/2`.  `SurvivorFastChartConclusion` gives, for every `k ≥ 2`,
the metric error of order `k` and the velocity error of order `k-1`.  The metric bound
at order `5` is therefore obtained with `k = 5`, and the velocity bound at order `1`
with `k = 2`; the two applications use the same chart family because the theorem's
conclusion quantifies over all `k` for one `F,V,Vf`.  The tube `4 a s^m` is contained
in the survivor tube `s^{m+1}` for large `s`, and the constants are combined by `max`.

This is the formal check requested by the packet that the survivor signature cleanly
feeds Section 11; no statement of Section 11 is assumed. -/
theorem survivorFastCharts_feeds_weightedFastCurvature
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (hSurv : SurvivorFastChartConclusion S K z)
    {a m : ℝ} (ha : 0 < a) (hm : 1 / 2 < m) :
    ∃ (F : ℝ → Sec10CylChart M)
      (V : ℝ → (y : Sec10Cyl) → TangentSpace Sec10CylModel y)
      (Vf : ℝ → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := CylinderModelSpace)
        (H := CylH) (I := Sec10CylModel) (M := Sec10Cyl) (n := (∞ : WithTop ℕ∞)) 1)
      (Cc : ℝ),
      0 ≤ Cc ∧ SmoothChartFamily F ∧
      IsMaterialVelocity (fun s : ℝ => (F s).toFun) V ∧
      (∀ (s : ℝ) (y : Sec10Cyl) (w : TangentSpace Sec10CylModel y),
        Vf s y (fun _ => w) =
          (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s).inner y
            (V s y - modelVelocity y) w) ∧
      ∀ᶠ s : ℝ in atTop,
        metricCkError
          (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) 5
          (tube (4 * a * s ^ m)) ≤ ENNReal.ofReal (Cc * s ^ (-(30 : ℝ))) ∧
        velocityCkError
          (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s) (Vf s) 1
          (tube (4 * a * s ^ m)) ≤ ENNReal.ofReal (Cc * s ^ (-(30 : ℝ))) := by
  obtain ⟨_q, F, V, Vf, _hTan, _hq, hSmooth, hMat, hVel, hAll⟩ := hSurv
  have hm1 : 0 < m + 1 := by linarith
  obtain ⟨s0, Cb5, hCb5, _hLoc5, hMV5, _hH5⟩ :=
    hAll (m + 1) 30 5 hm1 (by norm_num) (by norm_num)
  obtain ⟨s1, Cb2, hCb2, _hLoc2, hMV2, _hH2⟩ :=
    hAll (m + 1) 30 2 hm1 (by norm_num) (by norm_num)
  refine ⟨F, V, Vf, max Cb5 Cb2, le_max_of_le_left hCb5, hSmooth, hMat, hVel, ?_⟩
  filter_upwards [eventually_ge_atTop (max (max s0 s1) (4 * a + 1))] with s hs
  have hs0 : s0 ≤ s :=
    le_trans (le_max_left s0 s1) (le_trans (le_max_left (max s0 s1) (4 * a + 1)) hs)
  have hs1 : s1 ≤ s :=
    le_trans (le_max_right s0 s1) (le_trans (le_max_left (max s0 s1) (4 * a + 1)) hs)
  have hsa : 4 * a + 1 ≤ s := le_trans (le_max_right (max s0 s1) (4 * a + 1)) hs
  have hspos : 0 < s := by linarith
  have h4a : 4 * a ≤ s := by linarith
  have hsub : tube (4 * a * s ^ m) ⊆ tube (s ^ (m + 1)) := by
    intro y hy
    simp only [tube, Set.mem_ofPred_eq] at hy ⊢
    have hsm_nonneg : 0 ≤ s ^ m := Real.rpow_nonneg hspos.le m
    have hle : 4 * a * s ^ m ≤ s * s ^ m :=
      mul_le_mul_of_nonneg_right h4a hsm_nonneg
    have hpow : s * s ^ m = s ^ (m + 1) := by
      have h1 : s * s ^ m = s ^ (1 : ℝ) * s ^ m := by rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hspos]
      congr 1
      ring
    linarith
  have hCb_le : Cb5 ≤ max Cb5 Cb2 := le_max_left _ _
  have hCb2_le : Cb2 ≤ max Cb5 Cb2 := le_max_right _ _
  have hpow_nonneg : 0 ≤ s ^ (-(30 : ℝ)) := Real.rpow_nonneg hspos.le _
  constructor
  · refine le_trans (metricCkError_mono_tube hsub) (le_trans (hMV5 s hs0).2.1 ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCb_le hpow_nonneg)
  · refine le_trans (velocityCkError_mono_tube hsub) (le_trans (hMV2 s hs1).2.2 ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCb2_le hpow_nonneg)


/-- **The exact composition of `thm:survivor-fast-charts` with the repaired
`prop:weighted-fast-curvature`.**  The survivor conclusion supplies one chart family
`F`, a velocity `V`, a form `Vf` and a constant `Cc` satisfying the hypothesis block of
`PropWeightedFastCurvatureStatement` at the chosen `a` and `m` (the previous theorem).
Section 11 is universally quantified over that block, so applying it to this particular
family gives the exponential curvature decay on `tube (a' * s^m)`, with the exponent `β`
chosen by Section 11 from `a` and `a'` alone.

Two hypotheses are explicit because they are not part of `SurvivorFastChartConclusion`:
`IsSolutionOn S`, which Section 11 requires, and the Section 11 statement itself.  The
survivor theorem does not assert `IsSolutionOn`; that comes from the ambient Ricci-flow
setup in the main chain. -/
theorem weightedFastCurvature_of_survivor
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    {a : ℝ} (hW : PropWeightedFastCurvatureStatement S a)
    (hSol : IsSolutionOn (I := I3) S)
    (hSurv : SurvivorFastChartConclusion S K z)
    {m a' : ℝ} (ha : 0 < a) (hm : 1 / 2 < m)
    (ha' : 0 < a') (ha4 : a' < 4 * a) :
    ∃ (β : ℝ) (F : ℝ → Sec10CylChart M) (C' : ℝ),
      0 < β ∧ 0 ≤ C' ∧ ∀ᶠ s : ℝ in atTop,
        curvatureErrorSup
          (scaledChartMetric (F s) (S.base.metric (T - Real.exp (-s))) s)
          (tube (a' * s ^ m)) ≤ ENNReal.ofReal (C' * Real.exp (-β * s)) := by
  obtain ⟨F, V, Vf, Cc, hCc, hSmooth, hMat, hVel, hBound⟩ :=
    survivorFastCharts_feeds_weightedFastCurvature S K z hSurv ha hm
  obtain ⟨β, hβ, hAll⟩ := hW a' ha' ha4
  obtain ⟨C', hC', hCurv⟩ :=
    hAll m Cc F V Vf hSol hSmooth hMat hVel ha hm hCc hBound
  exact ⟨β, F, C', hβ, hC', hCurv⟩

/-! ## 5. A fidelity check on `cor:nonrapid-fixed-test` (Section 9) -/

/-- **The rapid-decay half of `cor:nonrapid-fixed-test` after the guard is removed by a
case split.**

The Lean statement `CorNonrapidFixedTestStatement`
(`GenericTypeI/Statements/Section09.lean:972`) places the "In particular, for every limit
`z` of regular poles with `(T-t)|Rm| → ∞`, `D_z(s) = O_B(s^{-B})`" conclusion *inside* the
implication whose hypothesis is `FailsRapidEntropyDecay z`.  The paper
(`paper/generic-type-i.tex`, lines 8928--8936) states that conclusion unconditionally.
The two readings nevertheless give the same rapid-decay consequence for a Type II pole
sequence, because `¬ FailsRapidEntropyDecay z` is definitionally `RapidEntropyDecay z`
(one pushes the negation through the existential `∃ B, 0 < B ∧ ¬ ∃ C, …`).  This lemma
records the case split and shows exactly what is needed to use the current statement:
the pole convergence in the `SpacetimeWithTerminalKernels` topology, which is stronger
than the kernel-density convergence `PoleKernelLimit`. -/
theorem rapidEntropyDecay_of_corNonrapidFixedTest
    [BoundarylessManifold I3 M]
    (h : CorNonrapidFixedTestStatement (M := M))
    {g0 : SmoothRiemannianMetric I3 M} {T : ℝ} {F : FlowTo g0 T}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel F.S K}
    (hmax : maximalTime (I := I3) (M := M) g0 < ⊤)
    (hT : T = (maximalTime (I := I3) (M := M) g0).toReal)
    (hclosed : IsClosedRicciFlowHeatKernel (S := F.S) (K := K))
    (hcyl : HasCylindricalTangent F K z)
    (p : ℕ → M) (t : ℕ → ℝ) (ht : ∀ i, t i ∈ Set.Ico 0 T)
    (htend : Tendsto t atTop (𝓝 T))
    (hcurv : ∀ C : ℝ, ∀ᶠ i in atTop, C < (T - t i) * flowCurvatureNorm F (t i) (p i))
    (hconv : Tendsto (fun i => Sum.inl (p i, (⟨t i, ht i⟩ : Set.Ico 0 T))) atTop
      (𝓝 (Sum.inr z))) :
    RapidEntropyDecay (F := F) (K := K) z := by
  by_cases hf : FailsRapidEntropyDecay (F := F) (K := K) z
  · exact (h g0 T F K z hmax hT hclosed hcyl hf).2 p t ht htend hcurv hconv
  · unfold FailsRapidEntropyDecay at hf
    push Not at hf
    exact hf


/-- **One-sided rapid decay plus nonnegativity gives the two-sided `Sec10` form.**

`RapidEntropyDecay` (the Section 9 vocabulary) bounds `D_z(s)` only from above, while
`Sec10RapidEntropyDecay` bounds `|D_z(s)|`.  The manuscript's `D_z = Θ_z - W_z` is
nonnegative by monotonicity of Perelman's `W`-entropy, but that monotonicity is not
proved in the snapshot.  This lemma isolates the exact extra hypothesis needed to pass
between the two vocabularies. -/
theorem sec10RapidEntropyDecay_of_rapid
    {g0 : SmoothRiemannianMetric I3 M} {T : ℝ} {F : FlowTo g0 T}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel F.S K}
    (h : RapidEntropyDecay (F := F) (K := K) z)
    (hnonneg : ∀ s : ℝ, 0 ≤ entropyDeficit (S := F.S) (K := K) z s) :
    Sec10RapidEntropyDecay (S := F.S) (K := K) z := by
  intro N
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst N
    obtain ⟨C, hC⟩ := h 1 (by norm_num)
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with s hs hs1
    rw [abs_of_nonneg (hnonneg s)]
    have hspos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    have hinv : s ^ (-(1 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg_one]
      exact inv_le_one_of_one_le₀ hs1
    have hpow_nonneg : 0 ≤ s ^ (-(1 : ℝ)) := Real.rpow_nonneg hspos.le _
    have hle : C * s ^ (-(1 : ℝ)) ≤ max C 0 := by
      by_cases hC0 : 0 ≤ C
      · have hstep : C * s ^ (-(1 : ℝ)) ≤ C * 1 :=
          mul_le_mul_of_nonneg_left hinv hC0
        have hstep' : C * s ^ (-(1 : ℝ)) ≤ C := by simpa using hstep
        exact le_trans hstep' (le_max_left C 0)
      · have hCneg : C ≤ 0 := le_of_not_ge hC0
        have hstep : C * s ^ (-(1 : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hCneg hpow_nonneg
        exact le_trans hstep (le_max_right C 0)
    refine ⟨hspos, ?_⟩
    simpa using le_trans hs hle
  · have hNpos' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    obtain ⟨C, hC⟩ := h (N : ℝ) hNpos'
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with s hs hspos
    rw [abs_of_nonneg (hnonneg s)]
    exact ⟨hspos, le_trans hs
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hspos.le _))⟩


/-! ## 6. The repaired model potential and its product-density computation -/

/-- The product model density `(4πτ)^{-1/2} e^{-x²/(4τ)}/(8π)` of the round cylinder
`S²_{√2} × ℝ`, with the paper's area normalization `8π` (line 1085).  This is the density
whose probability potential is the manuscript's `\bar f = x²/4 + log 2`. -/
noncomputable def sec10ProductModelDensity (τ : ℝ) (z : Sec10Cyl) : ℝ :=
  (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(z.2 ^ 2) / (4 * τ)) / (8 * Real.pi)

/-- **The repaired `modelPotential` is exactly the product model potential.**  At backward
time `1`, the probability potential of the product model density is `x²/4 + log 2`, which
is `modelPotential .product` after the repair of `GenericTypeI/Statements/Section10.lean`.
This is the Lean check that the repair matches the manuscript's constant `log(2/d)`
(`paper/generic-type-i.tex:1085` and `:9070`). -/
theorem sec10ProductModelDensity_perelmanPotential (z : Sec10Cyl) :
    perelmanPotential 3 1 (sec10ProductModelDensity 1) z = modelPotential .product z := by
  rw [modelPotential_product]
  unfold perelmanPotential sec10ProductModelDensity perelmanDensityPrefactor
  norm_num
  have h4pi : 0 < 4 * Real.pi := by positivity
  have h4pi' : (4 * Real.pi) ≠ 0 := ne_of_gt h4pi
  have hratio : (4 * Real.pi) ^ (-(1 / 2 : ℝ)) / (4 * Real.pi) ^ (-(3 / 2 : ℝ)) =
      4 * Real.pi := by
    rw [← Real.rpow_sub h4pi]
    norm_num
  rw [show ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-z.2 ^ 2 / 4) / (8 * Real.pi)) /
        (4 * Real.pi) ^ (-(3 / 2 : ℝ)) =
      ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) / (4 * Real.pi) ^ (-(3 / 2 : ℝ))) *
        Real.exp (-z.2 ^ 2 / 4) / (8 * Real.pi) by ring]
  rw [hratio]
  rw [show (4 * Real.pi) * Real.exp (-z.2 ^ 2 / 4) / (8 * Real.pi) =
      (1 / 2) * Real.exp (-z.2 ^ 2 / 4) by
    field_simp [h4pi']
    ring]
  rw [Real.log_mul (by norm_num : (1 / 2 : ℝ) ≠ 0) (Real.exp_ne_zero _)]
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  rw [Real.log_one]
  rw [Real.log_exp]
  norm_num
  ring

/-- On the two degree-two quotients the repaired model potential is `x²/4`, the value
used in the product-density computation after dividing the volume by `2`. -/
theorem modelPotential_eq_sq_div_four_of_ne_product (q : Sec10CylinderQuotient)
    (hq : q ≠ .product) (z : Sec10Cyl) :
    modelPotential q z = z.2 ^ 2 / 4 := by
  cases q <;> simp [modelPotential] at hq ⊢

/-! ## 7. Concrete three-quotient and reflected-case regressions -/

section ConcreteQuotientRegressions

open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

/-- Linear equivalence from the cylinder model space `EuclideanSpace ℝ (Fin 2) × ℝ` to
`M3 = EuclideanSpace ℝ (Fin 3)`. -/
def sec10ModelEquiv : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] M3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![p.1 0, p.1 1, p.2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      invFun := fun x => ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0, x 1], x 2)
      left_inv := fun p => by
        ext i
        · fin_cases i <;> simp
        · simp
      right_inv := fun x => by
        ext i
        fin_cases i <;> simp }

private lemma sec10_sigmaCompact_of_surj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SigmaCompactSpace X] (f : X → Y) (hf : Continuous f) (hsurj : Function.Surjective f) :
    SigmaCompactSpace Y := by
  refine ⟨⟨fun n => f '' compactCovering X n, fun n => (isCompact_compactCovering X n).image hf,
    ?_⟩⟩
  rw [← Set.image_iUnion, iUnion_compactCovering, Set.image_univ, hsurj.range_eq]

private lemma sec10_t2_of_twoPointQuotient {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] (tau : X → X) (htau : Continuous tau) (pi : X → Y)
    (hlocal : IsLocalHomeomorph pi) (hsurj : Function.Surjective pi)
    (hfib : ∀ x y : X, pi x = pi y ↔ y = x ∨ y = tau x) : T2Space Y := by
  have hopen : IsOpenQuotientMap pi := ⟨hsurj, hlocal.continuous, hlocal.isOpenMap⟩
  apply (t2Space_iff_of_isOpenQuotientMap hopen).mpr
  have hrel : {p : X × X | pi p.1 = pi p.2} =
      {p : X × X | p.2 = p.1} ∪ {p : X × X | p.2 = tau p.1} := by
    ext p
    exact hfib p.1 p.2
  rw [hrel]
  exact (isClosed_eq continuous_snd continuous_fst).union
    (isClosed_eq continuous_snd (htau.comp continuous_fst))

private local instance : SigmaCompactSpace Geometry.CylinderAntipodalQuotient :=
  sec10_sigmaCompact_of_surj Geometry.cylinderAntipodalQuotientMap
    Geometry.cylinderAntipodalQuotientMap_isLocalDiffeomorph.contMDiff.continuous
    Geometry.cylinderAntipodalQuotientMap_surjective

private local instance : T2Space Geometry.CylinderAntipodalQuotient :=
  sec10_t2_of_twoPointQuotient Geometry.cylinderAntipodalDiffeomorph
    Geometry.cylinderAntipodalDiffeomorph.continuous
    Geometry.cylinderAntipodalQuotientMap
    Geometry.cylinderAntipodalQuotientMap_isLocalDiffeomorph.isLocalHomeomorph
    Geometry.cylinderAntipodalQuotientMap_surjective
    (fun x y => by rw [eq_comm, Geometry.cylinderAntipodalQuotientMap_eq_iff])

private local instance : SigmaCompactSpace Geometry.CylinderDiagonalQuotient :=
  sec10_sigmaCompact_of_surj Geometry.cylinderDiagonalQuotientMap
    Geometry.cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff.continuous
    Geometry.cylinderDiagonalQuotientMap_surjective

private local instance : T2Space Geometry.CylinderDiagonalQuotient :=
  sec10_t2_of_twoPointQuotient Geometry.cylinderDiagonalDiffeomorph
    Geometry.cylinderDiagonalDiffeomorph.continuous
    Geometry.cylinderDiagonalQuotientMap
    Geometry.cylinderDiagonalQuotientMap_isLocalDiffeomorph.isLocalHomeomorph
    Geometry.cylinderDiagonalQuotientMap_surjective
    (fun x y => by rw [eq_comm, Geometry.cylinderDiagonalQuotientMap_eq_iff])

/-- `StandardModelCopy` for the product cylinder `S² × ℝ` over `M3`. -/
def sec10ProdCopy :
    DifferentialGeometry.Geometry.Topology.StandardModelCopy Sec10CylModel Sec10Cyl M3 :=
  DifferentialGeometry.Geometry.Topology.standardModelCopy sec10ModelEquiv

/-- `StandardModelCopy` for the untwisted cylinder quotient `ℝP² × ℝ` over `M3`. -/
def sec10UntwistedCopy :
    DifferentialGeometry.Geometry.Topology.StandardModelCopy Sec10CylModel
      Geometry.CylinderAntipodalQuotient M3 :=
  DifferentialGeometry.Geometry.Topology.standardModelCopy sec10ModelEquiv

/-- `StandardModelCopy` for the reflected cylinder quotient over `M3`. -/
def sec10ReflCopy :
    DifferentialGeometry.Geometry.Topology.StandardModelCopy Sec10CylModel
      Geometry.CylinderDiagonalQuotient M3 :=
  DifferentialGeometry.Geometry.Topology.standardModelCopy sec10ModelEquiv

/-- Concrete `Sec10CylChart` for the product cylinder. -/
def sec10_F_prod : Sec10CylChart sec10ProdCopy.Q where
  quotient := .product
  toFun := sec10ProdCopy.equiv
  smooth := sec10ProdCopy.equiv.contMDiff
  localDiff := sec10ProdCopy.equiv.isLocalDiffeomorph
  equivariant := fun _ => rfl

/-- Concrete `Sec10CylChart` for the untwisted quotient `CylinderAntipodalQuotient`. -/
def sec10_F_untwisted : Sec10CylChart sec10UntwistedCopy.Q where
  quotient := .untwisted
  toFun := sec10UntwistedCopy.equiv ∘ Geometry.cylinderAntipodalQuotientMap
  smooth := sec10UntwistedCopy.equiv.contMDiff.comp
    Geometry.cylinderAntipodalQuotientMap_isLocalDiffeomorph.contMDiff
  localDiff := fun z =>
    IsLocalDiffeomorphAt.comp (K := I3) (P := sec10UntwistedCopy.Q)
      (f := Geometry.cylinderAntipodalQuotientMap) (g := sec10UntwistedCopy.equiv) (x := z)
      (Geometry.cylinderAntipodalQuotientMap_isLocalDiffeomorph z)
      (sec10UntwistedCopy.equiv.isLocalDiffeomorph _)
  equivariant := fun z => by
    dsimp
    congr 1
    exact Geometry.cylinderAntipodalQuotientMap_eq_iff.mpr (Or.inr rfl)

/-- Concrete `Sec10CylChart` for the reflected quotient `CylinderDiagonalQuotient`. -/
def sec10_F_refl : Sec10CylChart sec10ReflCopy.Q where
  quotient := .reflected
  toFun := sec10ReflCopy.equiv ∘ Geometry.cylinderDiagonalQuotientMap
  smooth := sec10ReflCopy.equiv.contMDiff.comp
    Geometry.cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff
  localDiff := fun z =>
    IsLocalDiffeomorphAt.comp (K := I3) (P := sec10ReflCopy.Q)
      (f := Geometry.cylinderDiagonalQuotientMap) (g := sec10ReflCopy.equiv) (x := z)
      (Geometry.cylinderDiagonalQuotientMap_isLocalDiffeomorph z)
      (sec10ReflCopy.equiv.isLocalDiffeomorph _)
  equivariant := fun z => by
    dsimp
    congr 1
    exact Geometry.cylinderDiagonalQuotientMap_eq_iff.mpr (Or.inr rfl)

theorem sec10_F_prod_embedding : ∀ R : ℝ, Sec10QuotientTubeEmbedding sec10_F_prod R := by
  intro R p _ q _
  constructor
  · intro hpq
    exact Or.inl (sec10ProdCopy.equiv.injective hpq)
  · rintro (rfl | rfl) <;> rfl

theorem sec10_F_untwisted_embedding :
    ∀ R : ℝ, Sec10QuotientTubeEmbedding sec10_F_untwisted R := by
  intro R p _ q _
  constructor
  · intro hpq
    have hmap : Geometry.cylinderAntipodalQuotientMap p =
        Geometry.cylinderAntipodalQuotientMap q := sec10UntwistedCopy.equiv.injective hpq
    exact Geometry.cylinderAntipodalQuotientMap_eq_iff.mp hmap
  · rintro (rfl | rfl)
    · rfl
    · exact sec10_F_untwisted.equivariant q

theorem sec10_F_refl_embedding : ∀ R : ℝ, Sec10QuotientTubeEmbedding sec10_F_refl R := by
  intro R p _ q _
  constructor
  · intro hpq
    have hmap : Geometry.cylinderDiagonalQuotientMap p =
        Geometry.cylinderDiagonalQuotientMap q := sec10ReflCopy.equiv.injective hpq
    exact Geometry.cylinderDiagonalQuotientMap_eq_iff.mp hmap
  · rintro (rfl | rfl)
    · rfl
    · exact sec10_F_refl.equivariant q

/-- Retagging `sec10_F_refl.toFun` with `.product` produces a valid `Sec10CylChart` whose
`Sec10QuotientTubeEmbedding` fails on every `tube R` with `0 < R`; similarly any chart with
the same map and quotient `.untwisted` fails `Sec10QuotientTubeEmbedding _ R`. -/
def sec10_F_refl_retagged_product : Sec10CylChart sec10ReflCopy.Q where
  quotient := .product
  toFun := sec10_F_refl.toFun
  smooth := sec10_F_refl.smooth
  localDiff := sec10_F_refl.localDiff
  equivariant := fun _ => rfl

theorem sec10_F_refl_retagged_product_fails {R : ℝ} (hR : 0 < R) :
    ¬ Sec10QuotientTubeEmbedding sec10_F_refl_retagged_product R := by
  intro h
  have hq := sec10QuotientTubeEmbedding_unique_quotient (C₁ := sec10_F_refl)
    (C₂ := sec10_F_refl_retagged_product) hR rfl (sec10_F_refl_embedding R) h
  cases hq

theorem sec10_F_refl_retagged_untwisted_fails {C : Sec10CylChart sec10ReflCopy.Q}
    (hfun : C.toFun = sec10_F_refl.toFun) (hq : C.quotient = .untwisted)
    {R : ℝ} (hR : 0 < R) :
    ¬ Sec10QuotientTubeEmbedding C R := by
  intro h
  have heq := sec10QuotientTubeEmbedding_unique_quotient hR hfun.symm
    (sec10_F_refl_embedding R) h
  rw [hq] at heq
  cases heq

/-- All three concrete `Sec10CylChart` models satisfy `Sec10QuotientTubeEmbedding` for their
own quotient and fail for both others whenever `0 < R`. -/
theorem sec10_three_models_distinguished {R : ℝ} (hR : 0 < R) :
    (Sec10QuotientTubeEmbedding sec10_F_prod R ∧
      ∀ C : Sec10CylChart sec10ProdCopy.Q, C.toFun = sec10_F_prod.toFun →
        Sec10QuotientTubeEmbedding C R → C.quotient = .product) ∧
    (Sec10QuotientTubeEmbedding sec10_F_untwisted R ∧
      ∀ C : Sec10CylChart sec10UntwistedCopy.Q, C.toFun = sec10_F_untwisted.toFun →
        Sec10QuotientTubeEmbedding C R → C.quotient = .untwisted) ∧
    (Sec10QuotientTubeEmbedding sec10_F_refl R ∧
      ∀ C : Sec10CylChart sec10ReflCopy.Q, C.toFun = sec10_F_refl.toFun →
        Sec10QuotientTubeEmbedding C R → C.quotient = .reflected) := by
  refine ⟨⟨sec10_F_prod_embedding R, fun C hfun h => ?_⟩,
    ⟨sec10_F_untwisted_embedding R, fun C hfun h => ?_⟩,
    ⟨sec10_F_refl_embedding R, fun C hfun h => ?_⟩⟩
  · exact (sec10QuotientTubeEmbedding_unique_quotient hR hfun h
      (sec10_F_prod_embedding R))
  · exact (sec10QuotientTubeEmbedding_unique_quotient hR hfun h
      (sec10_F_untwisted_embedding R))
  · exact (sec10QuotientTubeEmbedding_unique_quotient hR hfun h
      (sec10_F_refl_embedding R))

/-- Given coherent chart data `D` with `D.quotient = .reflected`, the per-parameter
`propCoherentGrowingCharts_of` and the Step 3 gluing input produce a
`SurvivorFastChartConclusion` whose reflected witness preserves
`(D.C s).quotient = .reflected` and `Sec10QuotientTubeEmbedding` on `tube (s ^ m)`,
ruling out any `.product` or `.untwisted` retagging for `s ≥ max s0 1`. -/
theorem survivorFastChartConclusion_preserves_reflected
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel (S := S) (K := K))
    (D : Sec10CoherentChartFamily (S := S)) (hRefl : D.quotient = .reflected)
    (hTan : Sec05RestHasCylindricalTangent (S := S) (K := K) (T := T) (hT := hT) z
      CylinderKind.diagonal)
    (hLocalSmooth : Sec10CoherentLocalSmooth S D)
    (hEmb : Sec10CoherentQuotientEmbedding S D)
    (hMV : Sec10CoherentMetricVelocityBounds S K z D)
    (hCenter : Sec10CoherentCenterBounds S K z D)
    (hClosed : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hDens : HasSmoothDensity (S := S) (K := K) z)
    (hCyl : Sec10HasCylindricalTangent (S := S) (K := K) z)
    (hRapid : Sec10RapidEntropyDecay (S := S) (K := K) z)
    (hStep3 : Sec10Step3SimultaneousGluing S K z) :
    SurvivorFastChartConclusion S K z ∧
    (∀ s : ℝ, (D.C s).quotient = .reflected) ∧
    (∀ (m N : ℝ) (k : ℕ), 0 < m → 0 < N → 2 ≤ k →
      ∃ s0 : ℝ, ∀ s ≥ max s0 1,
        Sec10QuotientTubeEmbedding (D.C s) (s ^ m) ∧
        ∀ C' : Sec10CylChart M, C'.toFun = (D.C s).toFun →
          Sec10QuotientTubeEmbedding C' (s ^ m) → C'.quotient = .reflected) := by
  have hTan' : Sec05RestHasCylindricalTangent (S := S) (K := K) (T := T) (hT := hT) z
      D.quotient.toCylinderKind := by
    rw [hRefl]
    exact hTan
  let Dc : Sec10CoherentFamilyChoice (S := S) := Sec10CoherentFamilyChoice.const D
  have hDc : Dc = fun _ _ _ _ _ _ => D := rfl
  have hCoh : PropCoherentGrowingChartsStatement S K z := by
    refine propCoherentGrowingCharts_of S K z Dc ?_ ?_ ?_ ?_ ?_
    · intro m N k hm hN hk
      rw [hDc]
      exact hTan'
    · intro m N k hm hN hk
      rw [hDc]
      exact hLocalSmooth
    · intro m N k hm hN hk
      rw [hDc]
      exact hEmb
    · intro m N k hm hN hk
      rw [hDc]
      exact hMV
    · intro m N k hm hN hk
      rw [hDc]
      exact hCenter
  refine ⟨survivorFastChartConclusion_of_perParameter S K z hCoh hClosed hDens hCyl hRapid
    hStep3, ?_, ?_⟩
  · intro s
    rw [D.quotient_eq s, hRefl]
  · intro m N k hm hN hk
    obtain ⟨s0, hs0⟩ := hEmb m N k hm hN hk
    refine ⟨s0, fun s hs => ?_⟩
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hs)
    have hR : 0 < s ^ m := Real.rpow_pos_of_pos hs_pos m
    have hE := hs0 s (le_trans (le_max_left _ _) hs)
    refine ⟨hE, fun C' hfun hE' => ?_⟩
    have hq := sec10QuotientTubeEmbedding_unique_quotient hR hfun hE' hE
    rw [hq, D.quotient_eq s, hRefl]

end ConcreteQuotientRegressions

end GenericTypeI
