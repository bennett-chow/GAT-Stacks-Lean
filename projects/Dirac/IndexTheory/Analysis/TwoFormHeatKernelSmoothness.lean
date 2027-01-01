import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.SlotCorrectionComponent
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.PointwiseSmoothness
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import DifferentialGeometry.Analysis.Calculus.Smoothness.Tsum
import IndexTheory.Analysis.TwoFormHeatJetBound
import IndexTheory.Analysis.TwoFormHeatKernelSpectral
import IndexTheory.Analysis.TwoFormHeatSummability

/-! # Joint spatial regularity of the actual two-form heat kernel -/
noncomputable section
open Bundle Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff Topology Bundle

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private abbrev HeatMode (g : SmoothRiemannianMetric I M) :=
  Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
    Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))
private abbrev Eucl := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
private def eigenChart (α : M) (J : Fin 2 → Fin (Module.finrank ℝ E))
    (i : HeatMode g) : Eucl (E := E) → ℝ :=
  tensorComponentEuclideanChart g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform g o i))
    α Fin.elim0 J

private theorem weighted_eigenChart_jet_bound
    (α : M) (J : Fin 2 → Fin (Module.finrank ℝ E)) (m : ℕ)
    (s : ℝ) (hs : 0 < s) {K : Set (Eucl (E := E))}
    (hK : IsCompact K) (hKsub : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : HeatMode g) y, y ∈ K →
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * s) *
        ‖iteratedFDeriv ℝ m (eigenChart g o α J i) y‖ ≤ C := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C, hC, hbound⟩ := exists_twoFormHeat_chartDerivative_bound g o α J m s hs hK hKsub
  refine ⟨C, hC, fun i y hy => ?_⟩
  have h := hbound (twoFormCurvatureShiftedResolventEigenbasis g i) y hy
  rw [(twoFormCurvatureShiftedResolventEigenbasis g).orthonormal.norm_eq_one i, mul_one] at h
  rw [smoothTwoFormHeatSemigroup_eigenbasis, map_smul] at h
  have he : tensorComponentEuclideanChart g 0 2
      (Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * s) •
        smoothFormToTensor g (hodgeTwoFormEigenform g o i)) α Fin.elim0 J =
      fun z => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * s) •
        eigenChart g o α J i z := by
    funext z
    simp only [tensorComponentEuclideanChart, Function.comp_apply,
      tensorChartComponentRaw_smul, eigenChart, smul_eq_mul]
  rw [he, iteratedFDeriv_const_smul_apply'] at h
  · simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h
  exact (rawPullR_contDiffAt g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform g o i))
    α Fin.elim0 J (hKsub hy)).of_le (by exact_mod_cast le_top)

private def cooledChart (s : ℝ) (α : M) (J : Fin 2 → Fin (Module.finrank ℝ E))
    (i : HeatMode g) : Eucl (E := E) → ℝ :=
  fun z => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * s) *
    eigenChart g o α J i z

private theorem cooledChart_contDiffOn (s : ℝ) (α : M)
    (J : Fin 2 → Fin (Module.finrank ℝ E)) (i : HeatMode g) :
    ContDiffOn ℝ ∞ (cooledChart g o s α J i) (chartTargetEuclid (I := I) α) :=
  contDiffOn_const.mul (rawPullR_contDiffOn g 0 2
    (smoothFormToTensor g (hodgeTwoFormEigenform g o i)) α Fin.elim0 J)

private theorem cooledChart_jet_bound
    (α : M) (J : Fin 2 → Fin (Module.finrank ℝ E)) (m : ℕ)
    (s : ℝ) (hs : 0 < s) {K : Set (Eucl (E := E))}
    (hK : IsCompact K) (hKsub : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : HeatMode g) y, y ∈ K →
      ‖iteratedFDeriv ℝ m (cooledChart g o s α J i) y‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := weighted_eigenChart_jet_bound g o α J m s hs hK hKsub
  refine ⟨C, hC, fun i y hy => ?_⟩
  change ‖iteratedFDeriv ℝ m (fun z => Real.exp (-((i.1 : ℝ)⁻¹ -
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * s) • eigenChart g o α J i z) y‖ ≤ C
  rw [iteratedFDeriv_const_smul_apply']
  · simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hb i y hy
  exact (rawPullR_contDiffAt g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform g o i))
    α Fin.elim0 J (hKsub hy)).of_le (by exact_mod_cast le_top)

private theorem norm_iteratedFDeriv_comp_contraction_le
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → ℝ} {O : Set X}
    (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (L : Y →L[ℝ] X) (hL : ‖L‖ ≤ 1)
    (m : ℕ) {z : Y} (hz : L z ∈ O) :
    ‖iteratedFDeriv ℝ m (f ∘ L) z‖ ≤ ‖iteratedFDeriv ℝ m f (L z)‖ := by
  have hpre := hO.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right hf hO.uniqueDiffOn
    hpre.uniqueDiffOn hz (i := m) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen m hpre hz,
    iteratedFDerivWithin_of_isOpen m hO hz] at he
  rw [he]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg L) (fun _ _ => hL))

private theorem cooledChart_pair_jet_bound
    (α β : M) (J Q : Fin 2 → Fin (Module.finrank ℝ E)) (m : ℕ)
    (s : ℝ) (hs : 0 < s) {K L : Set (Eucl (E := E))}
    (hK : IsCompact K) (hL : IsCompact L)
    (hKsub : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hLsub : L ⊆ chartTargetEuclid (I := I) (M := M) β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : HeatMode g) z, z ∈ K ×ˢ L →
      ‖iteratedFDeriv ℝ m (fun q : Eucl (E := E) × Eucl (E := E) =>
        cooledChart g o s α J i q.1 * cooledChart g o s β Q i q.2) z‖ ≤ C := by
  choose A hA hleft using fun j : ℕ => cooledChart_jet_bound g o α J j s hs hK hKsub
  choose B hB hright using fun j : ℕ => cooledChart_jet_bound g o β Q j s hs hL hLsub
  refine ⟨∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A j * B (m - j),
    Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA j))
      (hB (m - j))), fun i z hz => ?_⟩
  let Oα := chartTargetEuclid (I := I) (M := M) α
  let Oβ := chartTargetEuclid (I := I) (M := M) β
  have hO : IsOpen (Oα ×ˢ Oβ) := (chartTargetEuclid_isOpen α).prod (chartTargetEuclid_isOpen β)
  have hzO : z ∈ Oα ×ˢ Oβ := ⟨hKsub hz.1, hLsub hz.2⟩
  have hf : ContDiffOn ℝ ∞
      (fun q : Eucl (E := E) × Eucl (E := E) => cooledChart g o s α J i q.1) (Oα ×ˢ Oβ) :=
    (cooledChart_contDiffOn g o s α J i).comp
    (contDiffOn_fst (s := Oα ×ˢ Oβ)) (fun _ h => h.1)
  have hh : ContDiffOn ℝ ∞
      (fun q : Eucl (E := E) × Eucl (E := E) => cooledChart g o s β Q i q.2) (Oα ×ˢ Oβ) :=
    (cooledChart_contDiffOn g o s β Q i).comp
    (contDiffOn_snd (s := Oα ×ˢ Oβ)) (fun _ h => h.2)
  have hb := norm_iteratedFDerivWithin_mul_le hf hh hO.uniqueDiffOn hzO
    (n := m) (by exact_mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hO hzO] at hb
  refine hb.trans (Finset.sum_le_sum fun j _ => ?_)
  have hl : ‖iteratedFDeriv ℝ j
      (fun q : Eucl (E := E) × Eucl (E := E) => cooledChart g o s α J i q.1) z‖ ≤ A j :=
    (norm_iteratedFDeriv_comp_contraction_le (chartTargetEuclid_isOpen α)
      (cooledChart_contDiffOn g o s α J i) (ContinuousLinearMap.fst ℝ (Eucl (E := E)) (Eucl (E := E)))
      (ContinuousLinearMap.norm_fst_le ..) j hzO.1).trans (hleft j i z.1 hz.1)
  have hr : ‖iteratedFDeriv ℝ (m - j)
      (fun q : Eucl (E := E) × Eucl (E := E) => cooledChart g o s β Q i q.2) z‖ ≤ B (m - j) :=
    (norm_iteratedFDeriv_comp_contraction_le (chartTargetEuclid_isOpen β)
      (cooledChart_contDiffOn g o s β Q i) (ContinuousLinearMap.snd ℝ (Eucl (E := E)) (Eucl (E := E)))
      (ContinuousLinearMap.norm_snd_le ..) (m - j) hzO.2).trans (hright (m - j) i z.2 hz.2)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)) hr
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hA j))

private def chartHeatMode (t : ℝ) (α β : M)
    (J Q : Fin 2 → Fin (Module.finrank ℝ E)) (i : HeatMode g) :
    Eucl (E := E) × Eucl (E := E) → ℝ := fun z =>
  Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
    (eigenChart g o α J i z.1 * eigenChart g o β Q i z.2)

private theorem chartHeatMode_contDiffOn (t : ℝ) (α β : M)
    (J Q : Fin 2 → Fin (Module.finrank ℝ E)) (i : HeatMode g) :
    ContDiffOn ℝ ∞ (chartHeatMode g o t α β J Q i)
      (chartTargetEuclid (I := I) α ×ˢ chartTargetEuclid (I := I) β) := by
  apply contDiffOn_const.mul
  exact ((rawPullR_contDiffOn g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform g o i))
    α Fin.elim0 J).comp contDiffOn_fst (fun _ h => h.1)).mul
    ((rawPullR_contDiffOn g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform g o i))
      β Fin.elim0 Q).comp contDiffOn_snd (fun _ h => h.2))

private theorem chartHeatMode_jet_majorant
    (α β : M) (J Q : Fin 2 → Fin (Module.finrank ℝ E)) (m : ℕ)
    (t : ℝ) (ht : 0 < t) {K L : Set (Eucl (E := E))}
    (hK : IsCompact K) (hL : IsCompact L)
    (hKsub : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hLsub : L ⊆ chartTargetEuclid (I := I) (M := M) β) :
    ∃ v : HeatMode g → ℝ, Summable v ∧ ∀ i z, z ∈ K ×ˢ L →
      ‖iteratedFDeriv ℝ m (chartHeatMode g o t α β J Q i) z‖ ≤ v i := by
  obtain ⟨C, _, hbound⟩ := cooledChart_pair_jet_bound g o α β J Q m
    (t / 4) (by positivity) hK hL hKsub hLsub
  refine ⟨fun i => C * Real.exp (-(t / 2) *
    ((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))),
    (summable_twoFormHeat_weights g o (half_pos ht)).mul_left C, fun i z hz => ?_⟩
  let r := (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)
  have he : chartHeatMode g o t α β J Q i = fun q =>
      Real.exp (-(t / 2) * r) •
        (cooledChart g o (t / 4) α J i q.1 * cooledChart g o (t / 4) β Q i q.2) := by
    funext q
    change Real.exp (-r * t) * (_ * _) = _
    have hexp : Real.exp (-(t / 2) * r) * Real.exp (-r * (t / 4)) *
        Real.exp (-r * (t / 4)) = Real.exp (-r * t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    dsimp only [cooledChart]
    rw [smul_eq_mul, ← hexp]
    ring
  rw [he, iteratedFDeriv_const_smul_apply']
  · simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simpa only [mul_comm C] using mul_le_mul_of_nonneg_left (hbound i z hz)
      (Real.exp_pos (-(t / 2) * r)).le
  have hO := (chartTargetEuclid_isOpen (I := I) α).prod (chartTargetEuclid_isOpen (I := I) β)
  exact (((cooledChart_contDiffOn g o (t / 4) α J i).comp contDiffOn_fst (fun _ h => h.1)).mul
    ((cooledChart_contDiffOn g o (t / 4) β Q i).comp contDiffOn_snd (fun _ h => h.2)))
    |>.contDiffAt (hO.mem_nhds ⟨hKsub hz.1, hLsub hz.2⟩) |>.of_le (by exact_mod_cast le_top)

private theorem joint_chart_series_contDiffOn
    (α β : M) (J Q : Fin 2 → Fin (Module.finrank ℝ E))
    (t : ℝ) (ht : 0 < t) {K L U V : Set (Eucl (E := E))}
    (hK : IsCompact K) (hL : IsCompact L)
    (hKsub : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hLsub : L ⊆ chartTargetEuclid (I := I) (M := M) β)
    (hU : IsOpen U) (hV : IsOpen V) (hUc : Convex ℝ U) (hVc : Convex ℝ V)
    (hUne : U.Nonempty) (hVne : V.Nonempty) (hUK : U ⊆ K) (hVL : V ⊆ L) :
    ContDiffOn ℝ ∞ (fun z => ∑' i : HeatMode g, chartHeatMode g o t α β J Q i z) (U ×ˢ V) := by
  choose v hv hb using fun k => chartHeatMode_jet_majorant g o α β J Q k t ht hK hL hKsub hLsub
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨y, hy⟩ := hVne
  refine DifferentialGeometry.Analysis.contDiffOn_tsum (v := v)
    (hU.prod hV).uniqueDiffOn (hUc.prod hVc) (fun i => ?_)
    (fun k _ => hv k) (fun k i z hz _ => ?_) (x₀ := (x, y)) ⟨hx, hy⟩
  · exact (chartHeatMode_contDiffOn g o t α β J Q i).mono
      (fun z hz => ⟨hKsub (hUK hz.1), hLsub (hVL hz.2)⟩)
  · rw [iteratedFDerivWithin_of_isOpen k (hU.prod hV) hz]
    exact hb k i z ⟨hUK hz.1, hVL hz.2⟩

private theorem joint_chart_series_contDiffAt
    (α β : M) (J Q : Fin 2 → Fin (Module.finrank ℝ E))
    (t : ℝ) (ht : 0 < t) {z : Eucl (E := E) × Eucl (E := E)}
    (hz : z ∈ chartTargetEuclid (I := I) α ×ˢ chartTargetEuclid (I := I) β) :
    ContDiffAt ℝ ∞ (fun w => ∑' i : HeatMode g, chartHeatMode g o t α β J Q i w) z := by
  obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp (chartTargetEuclid_isOpen (I := I) α) z.1 hz.1
  obtain ⟨s, hs, hbs⟩ := Metric.isOpen_iff.mp (chartTargetEuclid_isOpen (I := I) β) z.2 hz.2
  have hKr : Metric.closedBall z.1 (r / 2) ⊆ chartTargetEuclid (I := I) α := by
    intro x hx
    apply hbr
    rw [Metric.mem_ball]
    have hd := Metric.mem_closedBall.mp hx
    linarith
  have hLs : Metric.closedBall z.2 (s / 2) ⊆ chartTargetEuclid (I := I) β := by
    intro y hy
    apply hbs
    rw [Metric.mem_ball]
    have hd := Metric.mem_closedBall.mp hy
    linarith
  have hc := joint_chart_series_contDiffOn g o α β J Q t ht
    (isCompact_closedBall z.1 (r / 2)) (isCompact_closedBall z.2 (s / 2)) hKr hLs
    (U := Metric.ball z.1 (r / 2)) (V := Metric.ball z.2 (s / 2))
    Metric.isOpen_ball Metric.isOpen_ball (convex_ball _ _) (convex_ball _ _)
    ⟨z.1, Metric.mem_ball_self (half_pos hr)⟩ ⟨z.2, Metric.mem_ball_self (half_pos hs)⟩
    Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  exact hc.contDiffAt (prod_mem_nhds (Metric.ball_mem_nhds _ (half_pos hr))
    (Metric.ball_mem_nhds _ (half_pos hs)))

private theorem elementary_basis_repr {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {d k : ℕ}
    (B : Module.Basis (Fin d) ℝ X) (a : X [⋀^Fin k]→L[ℝ] ℝ) (P : Fin k ↪o Fin d) :
    (ContinuousAlternatingMap.elementaryCovectorBasis B).repr a P = a (B ∘ P) := by
  classical
  have h := congrArg (fun v : X [⋀^Fin k]→L[ℝ] ℝ => v (B ∘ P))
    ((ContinuousAlternatingMap.elementaryCovectorBasis B).sum_repr a)
  have hd (Q : Fin k ↪o Fin d) :
      Fin.multiKroneckerDelta (⇑Q) (⇑P) = if Q = P then (1 : ℝ) else 0 := by
    split_ifs with hQP
    · subst Q
      simpa using Fin.multiKroneckerDelta_comp_perm (R := ℝ) P.injective (Equiv.refl (Fin k))
    · exact Fin.multiKroneckerDelta_eq_zero (Equiv.Perm.orderEmb_ne_comp_perm hQP)
  simpa only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.elementaryCovectorBasis_apply,
    ContinuousAlternatingMap.elementaryCovector_basis_eval B B.cDualBasis B.cDualBasis_apply_self,
    hd, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] using h

private abbrev AltFiber (x : M) := TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ
private abbrev AltModel := E [⋀^Fin 2]→L[ℝ] ℝ
private local instance (x : M) : FiniteDimensional ℝ (AltFiber (I := I) x) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : FiniteDimensional ℝ (AltModel (E := E)) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private abbrev WedgeIndex := Fin 2 ↪o Fin (Module.finrank ℝ E)
private def wedgeModelBasis : Module.Basis (WedgeIndex (E := E)) ℝ (AltModel (E := E)) :=
  ContinuousAlternatingMap.elementaryCovectorBasis (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)
private abbrev altTriv (α : M) :=
  trivializationAt (AltModel (E := E)) (AltFiber (I := I)) α

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem altTriv_base {α x : M} (hx : x ∈ (chartAt H α).source) :
    x ∈ (altTriv (I := I) α).baseSet := by
  change x ∈ (chartAt H α).source ∩ Set.univ
  exact ⟨hx, Set.mem_univ x⟩

omit [I.Boundaryless] [T2Space M] in
private theorem raw_form_chart_component (a : DifferentialForm I M 2) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) (P : WedgeIndex (E := E)) :
    (wedgeModelBasis (E := E)).repr ((altTriv (I := I) α).continuousLinearMapAt ℝ x (a x)) P =
      tensorChartComponentRaw g 0 2 (smoothFormToTensor g a) α Fin.elim0 P x := by
  rw [wedgeModelBasis, elementary_basis_repr,
    (altTriv (I := I) α).continuousLinearMapAt_apply_of_mem ℝ (altTriv_base hx)]
  rw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply]
  rw [tensorChartComponentRaw_eq_chartFrame g 0 2 (smoothFormToTensor g a) α hx Fin.elim0 P]
  change (a x) (fun j => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber α (P j) x) =
    (MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (chartFrameBasisModel (I := I) (M := M) α x 0 Fin.elim0)) •
      (a x) (fun j => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber α (P j) x)
  erw [MixedSection.eval₀_apply, chartFrameBasisModel_apply, Fin.prod_univ_zero, one_smul]

private theorem metric_pairing_hasSum_functional
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {ι : Type*} (D : MetricFiberData A) (F : MetricFiberData B)
    (K : B →L[ℝ] A) (u : ι → A) (v : ι → B) (c : ι → ℝ)
    (hs : ∀ b a, HasSum (fun i => c i * F.inner b (v i) * D.inner (u i) a)
      (D.inner (K b) a)) (l : A →ₗ[ℝ] ℝ) (b : B) :
    HasSum (fun i => c i * F.inner b (v i) * l (u i)) (l (K b)) := by
  have hl (a : A) : D.inner a (D.flat.symm l) = l a := by
    rw [D.inner_comm]
    change D.flat (D.flat.symm l) a = l a
    rw [D.flat.apply_symm_apply]
  simpa only [hl] using hs b (D.flat.symm l)

private theorem metric_kernel_coordinate_sum
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {ι κ : Type*} [Fintype κ] (D : MetricFiberData A) (F : MetricFiberData B)
    (K : B →L[ℝ] A) (u : ι → A) (v : ι → B) (c : ι → ℝ)
    (hs : ∀ b a, HasSum (fun i => c i * F.inner b (v i) * D.inner (u i) a)
      (D.inner (K b) a)) (l : A →ₗ[ℝ] ℝ) (Bv : Module.Basis κ ℝ B)
    (S : κ → ℝ) (hS : ∀ q, HasSum (fun i => c i * l (u i) * Bv.repr (v i) q) (S q))
    (b : B) : l (K b) = ∑ q, S q * F.inner b (Bv q) := by
  classical
  have hk := metric_pairing_hasSum_functional D F K u v c hs l b
  have hsum := hasSum_sum (s := Finset.univ) (fun q _ => (hS q).mul_right (F.inner b (Bv q)))
  apply hk.unique
  convert hsum using 1
  ext i
  have hv := congrArg (F.flat b) (Bv.sum_repr (v i))
  simp only [map_sum, map_smul, smul_eq_mul] at hv
  calc
    c i * F.inner b (v i) * l (u i) =
        (c i * l (u i)) * ∑ q, Bv.repr (v i) q * F.inner b (Bv q) := by
      change c i * F.flat b (v i) * l (u i) = _
      rw [← hv]
      simp only [MetricFiberData.inner]
      ring
    _ = ∑ q, c i * l (u i) * Bv.repr (v i) q * F.inner b (Bv q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring

private def localWedge (α : M) (P : WedgeIndex (E := E)) (x : M) : AltFiber (I := I) x :=
  (altTriv (I := I) α).symmL ℝ x (wedgeModelBasis (E := E) P)

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem localWedge_contMDiffAt (α : M) (P : WedgeIndex (E := E)) {x : M}
    (hx : x ∈ (altTriv (I := I) α).baseSet) :
    ContMDiffAt I (I.prod 𝓘(ℝ, AltModel (E := E))) ∞
      (fun y => TotalSpace.mk' (AltModel (E := E)) y (localWedge (I := I) α P y)) x := by
  apply ((altTriv (I := I) α).contMDiffAt_section_iff hx).mpr
  apply (contMDiffAt_const (c := wedgeModelBasis (E := E) P)).congr_of_eventuallyEq
  filter_upwards [(altTriv (I := I) α).open_baseSet.mem_nhds hx] with y hy
  rw [localWedge, ← (altTriv (I := I) α).continuousLinearMapAt_apply_of_mem ℝ hy,
    (altTriv (I := I) α).continuousLinearMapAt_symmL hy]

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem metric_fiber_inner_exterior (x : M)
    (v w : AltFiber (I := I) x) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem localWedge_gram_contMDiffAt (α : M) (P Q : WedgeIndex (E := E)) {x : M}
    (hx : x ∈ (altTriv (I := I) α).baseSet) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y =>
      (twoFormMetricData g y).inner (localWedge (I := I) α P y) (localWedge (I := I) α Q y)) x := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) :=
    fun y => (tangentMetricData g y).metric.toNormedAddCommGroupOfTopology
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
    fun y => (tangentMetricData g y).metric.toInnerProductSpaceOfTopology
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  have hi := ((Bundle.contMDiff_alternatingRiemannianMetric_inner
    (IB := I) (n := ∞) (F := E) (TangentSpace I) 2) x).clm_bundle_apply₂
    (localWedge_contMDiffAt α P hx) (localWedge_contMDiffAt α Q hx)
  have he (y : M) (v w : AltFiber (I := I) y) :
      (twoFormMetricData g y).inner v w =
        (Bundle.alternatingRiemannianMetric (F := E) (TangentSpace I) 2).inner y v w := by
    rw [metric_fiber_inner_exterior, metricExteriorInnerAt_eq_inv_factorial_alternatingInner]
    norm_num
    ring
  simp only [Bundle.contMDiffAt_totalSpace] at hi
  have hs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y =>
      (Bundle.alternatingRiemannianMetric (F := E) (TangentSpace I) 2).inner y
        (localWedge (I := I) α P y) (localWedge (I := I) α Q y)) x := hi.2
  exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y => he y _ _))

private def rawHeatMatrix (t : ℝ) (α β : M)
    (P Q : WedgeIndex (E := E)) (z : M × M) : ℝ :=
  ∑' i : HeatMode g,
    Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
      (tensorChartComponentRaw g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform g o i))
          α Fin.elim0 P z.1 *
        tensorChartComponentRaw g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform g o i))
          β Fin.elim0 Q z.2)

private theorem eigenChart_at_chart (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) (P : WedgeIndex (E := E)) (i : HeatMode g) :
    eigenChart g o α P i (toEuclidean (E := E) (extChartAt I α x)) =
      tensorChartComponentRaw g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform g o i))
        α Fin.elim0 P x := by
  simp only [eigenChart, tensorComponentEuclideanChart, Function.comp_apply,
    symm_toEuclidean_symm_toEuclidean_extChartAt α hx]

private theorem rawHeatMatrix_hasSum
    (t : ℝ) (ht : 0 < t) (α β : M) (P Q : WedgeIndex (E := E)) {x y : M}
    (hx : x ∈ (chartAt H α).source) (hy : y ∈ (chartAt H β).source) :
    HasSum (fun i : HeatMode g =>
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
        (tensorChartComponentRaw g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform g o i))
            α Fin.elim0 P x *
          tensorChartComponentRaw g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform g o i))
            β Fin.elim0 Q y)) (rawHeatMatrix g o t α β P Q (x, y)) := by
  let a := toEuclidean (E := E) (extChartAt I α x)
  let b := toEuclidean (E := E) (extChartAt I β y)
  have ha := toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) α hx
  have hb := toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) β hy
  obtain ⟨v, hv, hbound⟩ := chartHeatMode_jet_majorant g o α β P Q 0 t ht
    (isCompact_singleton (x := a)) (isCompact_singleton (x := b))
    (Set.singleton_subset_iff.mpr ha) (Set.singleton_subset_iff.mpr hb)
  have hs : Summable (fun i : HeatMode g => chartHeatMode g o t α β P Q i (a, b)) :=
    Summable.of_norm_bounded hv (fun i => by
      simpa only [norm_iteratedFDeriv_zero] using hbound i (a, b) ⟨rfl, rfl⟩)
  have he (i : HeatMode g) : chartHeatMode g o t α β P Q i (a, b) =
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
        (tensorChartComponentRaw g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform g o i))
            α Fin.elim0 P x *
          tensorChartComponentRaw g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform g o i))
            β Fin.elim0 Q y) := by
    simp only [chartHeatMode, a, b, eigenChart_at_chart g o α hx, eigenChart_at_chart g o β hy]
  exact (hs.congr he).hasSum

private theorem rawHeatMatrix_contMDiffAt_center
    (t : ℝ) (ht : 0 < t) (α β : M) (P Q : WedgeIndex (E := E)) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, ℝ) ∞ (rawHeatMatrix g o t α β P Q) (α, β) := by
  let a := toEuclidean (E := E) (extChartAt I α α)
  let b := toEuclidean (E := E) (extChartAt I β β)
  have hG := joint_chart_series_contDiffAt g o α β P Q t ht
    (z := (a, b)) ⟨toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) α (mem_chart_source H α),
      toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) β (mem_chart_source H β)⟩
  let F : M × M → Eucl (E := E) × Eucl (E := E) := fun z =>
    (toEuclidean (E := E) (extChartAt I α z.1), toEuclidean (E := E) (extChartAt I β z.2))
  have hα : ContMDiffAt I 𝓘(ℝ, Eucl (E := E)) ∞
      (fun x => toEuclidean (E := E) (extChartAt I α x)) α :=
    (toEuclidean (E := E)).toContinuousLinearMap.contMDiff.contMDiffAt.comp α
      (contMDiffAt_extChartAt (I := I))
  have hβ : ContMDiffAt I 𝓘(ℝ, Eucl (E := E)) ∞
      (fun y => toEuclidean (E := E) (extChartAt I β y)) β :=
    (toEuclidean (E := E)).toContinuousLinearMap.contMDiff.contMDiffAt.comp β
      (contMDiffAt_extChartAt (I := I))
  have hF : ContMDiffAt (I.prod I) 𝓘(ℝ, Eucl (E := E) × Eucl (E := E)) ∞ F (α, β) :=
    (hα.comp (α, β) contMDiffAt_fst).prodMk_space (hβ.comp (α, β) contMDiffAt_snd)
  apply (hG.comp_contMDiffAt (f := F) (x := (α, β)) hF).congr_of_eventuallyEq
  have hnx := (continuous_fst.tendsto (α, β))
    ((chartAt H α).open_source.mem_nhds (mem_chart_source H α))
  have hny := (continuous_snd.tendsto (α, β))
    ((chartAt H β).open_source.mem_nhds (mem_chart_source H β))
  filter_upwards [hnx, hny] with z hx hy
  apply tsum_congr
  intro i
  simp only [F, chartHeatMode, eigenChart_at_chart g o α hx,
    eigenChart_at_chart g o β hy]

private theorem kernel_chart_coordinate_eq
    (t : ℝ) (ht : 0 < t) (α β : M) (P J : WedgeIndex (E := E)) {x y : M}
    (hx : x ∈ (chartAt H α).source) (hy : y ∈ (chartAt H β).source) :
    (wedgeModelBasis (E := E)).repr ((altTriv (I := I) α).continuousLinearMapAt ℝ x
      (twoFormHeatKernel g o t ht x y (localWedge (I := I) β J y))) P =
      ∑ Q, rawHeatMatrix g o t α β P Q (x, y) *
        (twoFormMetricData g y).inner (localWedge (I := I) β J y) (localWedge (I := I) β Q y) := by
  classical
  let l : AltFiber (I := I) x →ₗ[ℝ] ℝ :=
    ((wedgeModelBasis (E := E)).coord P).comp
      ((altTriv (I := I) α).continuousLinearMapAt ℝ x).toLinearMap
  let By : Module.Basis (WedgeIndex (E := E)) ℝ (AltFiber (I := I) y) :=
    (wedgeModelBasis (E := E)).map
      ((altTriv (I := I) β).continuousLinearEquivAt ℝ y (altTriv_base hy)).symm.toLinearEquiv
  have hBy (Q : WedgeIndex (E := E)) : By Q = localWedge (I := I) β Q y := by
    change ((altTriv (I := I) β).continuousLinearEquivAt ℝ y (altTriv_base hy)).symm
      (wedgeModelBasis (E := E) Q) = _
    rw [(altTriv (I := I) β).symm_continuousLinearEquivAt_eq (altTriv_base hy)]
    rfl
  have hrepr (a : AltFiber (I := I) y) (Q : WedgeIndex (E := E)) :
      By.repr a Q = (wedgeModelBasis (E := E)).repr
        ((altTriv (I := I) β).continuousLinearMapAt ℝ y a) Q := by
    simp only [By, Module.Basis.map_repr, LinearEquiv.trans_apply,
      ContinuousLinearEquiv.coe_symm_toLinearEquiv, ContinuousLinearEquiv.symm_symm]
    rw [(altTriv (I := I) β).coe_continuousLinearEquivAt_eq (altTriv_base hy)]
  have hS (Q : WedgeIndex (E := E)) :
      HasSum (fun i : HeatMode g =>
        Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
          l (hodgeTwoFormEigenform g o i x) * By.repr (hodgeTwoFormEigenform g o i y) Q)
        (rawHeatMatrix g o t α β P Q (x, y)) := by
    convert rawHeatMatrix_hasSum g o t ht α β P Q hx hy using 1
    ext i
    change _ * ((wedgeModelBasis (E := E)).repr
      ((altTriv (I := I) α).continuousLinearMapAt ℝ x (hodgeTwoFormEigenform g o i x)) P) *
        By.repr (hodgeTwoFormEigenform g o i y) Q = _
    rw [hrepr, raw_form_chart_component g _ α hx, raw_form_chart_component g _ β hy]
    ring
  have hk := metric_kernel_coordinate_sum (twoFormMetricData g x) (twoFormMetricData g y)
    (twoFormHeatKernel g o t ht x y) (fun i : HeatMode g => hodgeTwoFormEigenform g o i x)
    (fun i : HeatMode g => hodgeTwoFormEigenform g o i y)
    (fun i : HeatMode g => Real.exp
      (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t))
    (fun v w => hasSum_twoFormHeatKernel_inner g o t ht x y v w)
    l By (fun Q => rawHeatMatrix g o t α β P Q (x, y)) hS (localWedge (I := I) β J y)
  change (wedgeModelBasis (E := E)).repr
    ((altTriv (I := I) α).continuousLinearMapAt ℝ x
      (twoFormHeatKernel g o t ht x y (localWedge (I := I) β J y))) P = _ at hk
  simpa only [hBy] using hk

private def kernelInChart (t : ℝ) (ht : 0 < t) (α β : M) (z : M × M) :
    AltModel (E := E) →L[ℝ] AltModel (E := E) :=
  ((altTriv (I := I) α).continuousLinearMapAt ℝ z.1).comp
    ((twoFormHeatKernel g o t ht z.1 z.2).comp ((altTriv (I := I) β).symmL ℝ z.2))

private theorem rawHeatMatrix_gram_sum_contMDiffAt
    (t : ℝ) (ht : 0 < t) (α β : M) (P J : WedgeIndex (E := E)) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun z : M × M =>
      ∑ Q : WedgeIndex (E := E), rawHeatMatrix g o t α β P Q z *
        (twoFormMetricData g z.2).inner (localWedge (I := I) β J z.2)
          (localWedge (I := I) β Q z.2)) (α, β) := by
  classical
  have hterm (Q : WedgeIndex (E := E)) :
      ContMDiffAt (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun z : M × M =>
        rawHeatMatrix g o t α β P Q z *
          (twoFormMetricData g z.2).inner (localWedge (I := I) β J z.2)
            (localWedge (I := I) β Q z.2)) (α, β) := by
    have hgram : ContMDiffAt (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun z : M × M =>
        (twoFormMetricData g z.2).inner (localWedge (I := I) β J z.2)
          (localWedge (I := I) β Q z.2)) (α, β) :=
      (localWedge_gram_contMDiffAt g β J Q (altTriv_base (mem_chart_source H β))).comp
        (f := fun z : M × M => z.2) (α, β) contMDiffAt_snd
    exact (rawHeatMatrix_contMDiffAt_center g o t ht α β P Q).mul hgram
  exact contMDiffAt_finsetSum (t := Finset.univ) (fun Q _ => hterm Q)

private theorem kernelInChart_coordinate_contMDiffAt
    (t : ℝ) (ht : 0 < t) (α β : M) (P J : WedgeIndex (E := E)) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun z =>
      (wedgeModelBasis (E := E)).repr
        (kernelInChart g o t ht α β z (wedgeModelBasis (E := E) J)) P) (α, β) := by
  classical
  have hs := rawHeatMatrix_gram_sum_contMDiffAt g o t ht α β P J
  apply hs.congr_of_eventuallyEq
  have hnx := (continuous_fst.tendsto (α, β))
    ((chartAt H α).open_source.mem_nhds (mem_chart_source H α))
  have hny := (continuous_snd.tendsto (α, β))
    ((chartAt H β).open_source.mem_nhds (mem_chart_source H β))
  filter_upwards [hnx, hny] with z hx hy
  change (wedgeModelBasis (E := E)).repr
    ((altTriv (I := I) α).continuousLinearMapAt ℝ z.1
      (twoFormHeatKernel g o t ht z.1 z.2 (localWedge (I := I) β J z.2))) P = _
  exact kernel_chart_coordinate_eq g o t ht α β P J (x := z.1) (y := z.2) hx hy

private theorem kernelInChart_basis_contMDiffAt
    (t : ℝ) (ht : 0 < t) (α β : M) (J : WedgeIndex (E := E)) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, AltModel (E := E)) ∞
      (fun z => kernelInChart g o t ht α β z (wedgeModelBasis (E := E) J)) (α, β) := by
  let e := (wedgeModelBasis (E := E)).equivFunL
  have hc : ContMDiffAt (I.prod I) 𝓘(ℝ, WedgeIndex (E := E) → ℝ) ∞
      (fun z => e (kernelInChart g o t ht α β z (wedgeModelBasis (E := E) J))) (α, β) :=
    contMDiffAt_pi_space.mpr (fun P => kernelInChart_coordinate_contMDiffAt g o t ht α β P J)
  convert e.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp (α, β) hc using 1
  funext z
  exact (e.symm_apply_apply _).symm

private theorem kernelInChart_contMDiffAt (t : ℝ) (ht : 0 < t) (α β : M) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, AltModel (E := E) →L[ℝ] AltModel (E := E)) ∞
      (kernelInChart g o t ht α β) (α, β) := by
  classical
  apply contMDiffAt_clm_of_pointwise
  intro v
  have hs : ContMDiffAt (I.prod I) 𝓘(ℝ, AltModel (E := E)) ∞ (fun z =>
      ∑ J : WedgeIndex (E := E), (wedgeModelBasis (E := E)).repr v J •
        kernelInChart g o t ht α β z (wedgeModelBasis (E := E) J)) (α, β) :=
    contMDiffAt_finsetSum (fun J _ =>
      (contMDiffAt_const (I := I.prod I) (I' := 𝓘(ℝ, ℝ))
        (c := (wedgeModelBasis (E := E)).repr v J)).smul
      (kernelInChart_basis_contMDiffAt g o t ht α β J))
  convert hs using 1
  funext z
  calc
    _ = kernelInChart g o t ht α β z
        (∑ J, (wedgeModelBasis (E := E)).repr v J • wedgeModelBasis (E := E) J) := by
      rw [(wedgeModelBasis (E := E)).sum_repr]
    _ = _ := by simp only [map_sum, map_smul]

private local instance pullbackAltNormed (f : M × M → M) :
    ∀ p, NormedAddCommGroup ((f *ᵖ (AltFiber (I := I))) p) :=
  fun p => inferInstanceAs (NormedAddCommGroup (AltFiber (I := I) (f p)))

private local instance pullbackAltSpace (f : M × M → M) :
    ∀ p, NormedSpace ℝ ((f *ᵖ (AltFiber (I := I))) p) :=
  fun p => inferInstanceAs (NormedSpace ℝ (AltFiber (I := I) (f p)))

private local instance kernelHomTopology :
    TopologicalSpace (TotalSpace (AltModel (E := E) →L[ℝ] AltModel (E := E))
      (fun p : M × M =>
        (((ContMDiffMap.snd : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber (I := I))) p) →L[ℝ]
        (((ContMDiffMap.fst : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber (I := I))) p))) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (AltModel (E := E)) ((ContMDiffMap.snd : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber (I := I)))
    (AltModel (E := E)) ((ContMDiffMap.fst : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber (I := I)))

private local instance kernelHomFiber :
    FiberBundle (AltModel (E := E) →L[ℝ] AltModel (E := E))
      (fun p : M × M =>
        (((ContMDiffMap.snd : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber (I := I))) p) →L[ℝ]
        (((ContMDiffMap.fst : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber (I := I))) p)) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    (AltModel (E := E)) ((ContMDiffMap.snd : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber (I := I)))
    (AltModel (E := E)) ((ContMDiffMap.fst : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber (I := I)))

/-- At each fixed positive time, the actual two-form heat kernel is a jointly
smooth section of the Hom bundle from the second pulled-back fiber to the first. -/
def twoFormHeatKernelSection (t : ℝ) (ht : 0 < t) :
    ContMDiffSection (I.prod I)
      ((E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun p : M × M =>
        (((ContMDiffMap.snd : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ
          (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)) p) →L[ℝ]
        (((ContMDiffMap.fst : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ
          (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)) p)) :=
  ⟨fun p => twoFormHeatKernel g o t ht p.1 p.2, by
    intro p
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    apply (kernelInChart_contMDiffAt g o t ht p.1 p.2).congr_of_eventuallyEq
    have hnx := (continuous_fst.tendsto p)
      ((chartAt H p.1).open_source.mem_nhds (mem_chart_source H p.1))
    have hny := (continuous_snd.tendsto p)
      ((chartAt H p.2).open_source.mem_nhds (mem_chart_source H p.2))
    filter_upwards [hnx, hny] with z hx hy
    apply ContinuousLinearMap.ext
    intro v
    let ex := altTriv (I := I) p.1
    let ey := altTriv (I := I) p.2
    let fx : C^∞⟮I.prod I, M × M; I, M⟯ := ContMDiffMap.fst
    let fy : C^∞⟮I.prod I, M × M; I, M⟯ := ContMDiffMap.snd
    have hx' : z.1 ∈ ex.baseSet := altTriv_base hx
    have hy' : z.2 ∈ ey.baseSet := altTriv_base hy
    have hpx : z ∈ (ex.pullback fx).baseSet := hx'
    have hpy : z ∈ (ey.pullback fy).baseSet := hy'
    change (ex.pullback fx).continuousLinearMapAt ℝ z
      (twoFormHeatKernel g o t ht z.1 z.2 ((ey.pullback fy).symmL ℝ z v)) =
        ex.continuousLinearMapAt ℝ z.1
          (twoFormHeatKernel g o t ht z.1 z.2 (ey.symmL ℝ z.2 v))
    have hsymm : (ey.pullback fy).symmL ℝ z v = ey.symmL ℝ z.2 v := by
      rw [(ey.pullback fy).symmL_apply hpy, ey.symmL_apply hy',
        (ey.pullback fy).symm_apply hpy]
      rfl
    rw [hsymm]
    erw [(ex.pullback fx).continuousLinearMapAt_apply_of_mem ℝ hpx]⟩

/-- The smooth section is exactly the kernel constructed from heat evaluation. -/
@[simp] theorem twoFormHeatKernelSection_apply (t : ℝ) (ht : 0 < t) (p : M × M) :
    twoFormHeatKernelSection g o t ht p = twoFormHeatKernel g o t ht p.1 p.2 := rfl

end IndexTheory.Analysis
