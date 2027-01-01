/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.DimensionThree.PositiveRicci.Hamilton
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Blowup
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RicciControlsRiemann

/-! # Hamilton's three-manifold theorem and the first scalar records

Lean 4.36.0, DifferentialGeometry v1.0.0 at 260d78bde1734eea2c25ed8b015c254d680f481f.
See https://ricciflow.org/threetheorems/hamilton/lean/hamilton-v1.html.
The first-hit argument is adapted from the book's PrescribedHamiltonRecords.lean.
The metric calculation uses the signed first trace and the full four-tensor norm.
-/

set_option autoImplicit false

namespace HamiltonChapter

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.DimensionThree.PositiveRicci
open DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

section Statement

universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]

/-- Starting from the given positive-Ricci metric, obtain a round metric on M and
a diffeomorphism from M to a spherical quotient. No orientation is supplied. -/
theorem round_metric_and_quotient (hdim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) (hpos : positiveRicciMetric g₀) :
    (∃ g : SmoothRiemannianMetric I M, constantPositiveSectionalCurvatureMetric g) ∧
    ∃ D : RoundSphereQuotient.{0, u} (EuclideanSpace ℝ (Fin 4)) 3,
      Nonempty (M ≃ₘ⟮I, 𝓡 3⟯ D.Q) := by
  have hM : isClosedThreeManifold (I := I) (M := M) :=
    ⟨inferInstance, inferInstance, inferInstance, hdim⟩
  obtain ⟨hround, ⟨model⟩⟩ :=
    DifferentialGeometry.RicciFlow.Perelman.DimensionThree.PositiveRicci.hamilton_positive_ricci
      (I := I) (M := M) hM ⟨g₀, hpos⟩
  exact ⟨hround, model.quotient, ⟨model.equiv⟩⟩

end Statement

section Estimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- In dimension three nonnegative Ricci curvature controls the full tensor.
The trace used in reconstruction carries a minus sign on both Ricci and scalar. -/
theorem curvature_bound (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (hric : RicciNonnegAt (metricRicciAt g x)) :
    0 ≤ metricScalarAt g x ∧
    normSq0S g x 4 (metricRm04At g x) ≤ 3 * (metricScalarAt g x) ^ 2 := by
  obtain ⟨e, a, b, c, he, hd, ha, hb, hc⟩ :=
    ricciEigenBasis3 g (metricRicciAt g x) hdim (metricRicciAt_symm g x) hric
  have hs : metricScalarAt g x = ricciEigenScalar3 a b c :=
    scalar_eq_of_scalarRealizesRicciTraceAt_of_ricciDiagAt
      (scalarRealizesRicciTraceAt_delta3 g (metricRicciAt g x) he) hd
  have hneg : RicciDiagAt (-(metricRicciAt g x)) (-(metricScalarAt g x)) (-a) (-b) (-c) e := by
    constructor
    · rw [hs]
      unfold ricciEigenScalar3
      ring
    · intro i j
      change -ricciCompAt e (metricRicciAt g x) i j = ricciDiag3 (-a) (-b) (-c) i j
      rw [hd.2 i j]
      fin_cases i <;> fin_cases j <;> simp [ricciDiag3]
  have htrace := metricRiemannFromRicci3DTraceDataAt g x e he
  constructor
  · rw [hs]
    exact add_nonneg (add_nonneg ha hb) hc
  · rw [normSq0S_four_eq_standardRmNormSq3 he, standardRmNormSq3_at htrace hneg, hs]
    unfold rmSecNormSq3 sec12Ric3 sec13Ric3 sec23Ric3 ricciEigenScalar3
    linear_combination sectional_norm_sq_le_three_mul_scalar_sq a b c ha hb hc

end Estimate

end HamiltonChapter

namespace HamiltonChapter

open Filter Set
open scoped Topology

/-- On a compact spacetime slab the level set has a point with least time.
Every earlier value is strictly smaller than the level. -/
private theorem first_hit_on_slab {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {F : ℝ × M → ℝ} {V L : ℝ} (hV : 0 ≤ V)
    (hc : ContinuousOn F (Icc 0 V ×ˢ univ)) (hstart : ∀ x : M, F (0, x) < L)
    {z : M} (hend : L < F (V, z)) :
    ∃ (t : ℝ) (p : M), 0 < t ∧ t ≤ V ∧ F (t, p) = L ∧
      (∀ x : M, F (t, x) ≤ L) ∧ ∀ u ∈ Ico 0 t, ∀ x : M, F (u, x) < L := by
  let G := fun q : Icc 0 V × M => F (q.1.1, q.2)
  have hG : Continuous G :=
    hc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun q => ⟨q.1.2, mem_univ _⟩)
  let S := {q : Icc 0 V × M | G q = L}
  have hclosed : IsClosed S := isClosed_eq hG continuous_const
  have hcurve {u : ℝ} (hu : u ≤ V) (x : M) :
      ContinuousOn (fun r => F (r, x)) (Icc 0 u) :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hr => ⟨⟨hr.1, hr.2.trans hu⟩, mem_univ _⟩)
  obtain ⟨w, hw, hwL⟩ := intermediate_value_Icc hV (hcurve le_rfl z)
    ⟨(hstart z).le, hend.le⟩
  have hne : S.Nonempty := ⟨(⟨w, hw⟩, z), hwL⟩
  obtain ⟨q, hq, hleast⟩ := hclosed.isCompact.exists_isMinOn hne
    (continuous_subtype_val.comp continuous_fst).continuousOn
  have hqL : F ((q.1 : ℝ), q.2) = L := hq
  have hpos : 0 < (q.1 : ℝ) := lt_of_le_of_ne q.1.2.1 (by
    intro he
    exact (hstart q.2).ne (by simpa only [← he] using hqL))
  have hearly {u : ℝ} (hu : u ∈ Ico 0 (q.1 : ℝ)) (x : M) : F (u, x) < L := by
    by_contra! h
    obtain ⟨w, hw, hwL⟩ := intermediate_value_Icc hu.1 (hcurve (hu.2.le.trans q.1.2.2) x)
      ⟨(hstart x).le, h⟩
    have hmin : (q.1 : ℝ) ≤ w :=
      hleast (show (⟨w, hw.1, hw.2.trans (hu.2.le.trans q.1.2.2)⟩, x) ∈ S from hwL)
    exact (not_lt_of_ge hmin) (hw.2.trans_lt hu.2)
  refine ⟨q.1, q.2, hpos, q.1.2.2, hqL, ?_, fun _ hu x => hearly hu x⟩
  intro x
  by_contra! hmore
  obtain ⟨w, hw, hwL⟩ := intermediate_value_Ioo hpos.le (hcurve q.1.2.2 x) ⟨hstart x, hmore⟩
  exact (hearly ⟨hw.1.le, hw.2⟩ x).ne hwL

private theorem first_record_sequence {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {F : ℝ × M → ℝ} {T : ℝ}
    (hcont : ∀ V < T, ContinuousOn F (Icc 0 V ×ˢ univ))
    (hunb : ∀ C : ℝ, ∃ v ∈ Ico 0 T, ∃ x : M, C < F (v, x))
    {L : ℕ → ℝ} (hinc : StrictMono L) (hL : Tendsto L atTop atTop)
    (hstart : ∀ x : M, F (0, x) < L 0) :
    ∃ (t : ℕ → ℝ) (p : ℕ → M), StrictMono t ∧ Tendsto t atTop (𝓝 T) ∧
      ∀ i, t i ∈ Ioo 0 T ∧ F (t i, p i) = L i ∧ (∀ x : M, F (t i, x) ≤ L i) ∧
        ∀ u ∈ Ico 0 (t i), ∀ x : M, F (u, x) < L i := by
  have hselect (i : ℕ) : ∃ (t : ℝ) (p : M), t ∈ Ioo 0 T ∧ F (t, p) = L i ∧
      (∀ x : M, F (t, x) ≤ L i) ∧ ∀ u ∈ Ico 0 t, ∀ x : M, F (u, x) < L i := by
    obtain ⟨v, hv, z, hz⟩ := hunb (L i)
    obtain ⟨t, p, ht0, htv, hp, hmax, hprev⟩ := first_hit_on_slab hv.1 (hcont v hv.2)
      (fun x => (hstart x).trans_le (hinc.monotone (Nat.zero_le i))) hz
    exact ⟨t, p, ⟨ht0, htv.trans_lt hv.2⟩, hp, hmax, hprev⟩
  choose t p ht hmark hmax hprev using hselect
  have hmono : StrictMono t := by
    intro i j hij
    by_contra! hji
    rcases hji.eq_or_lt with he | hlt
    · have h := hmax i (p j)
      rw [← he, hmark j] at h
      exact (hinc hij).not_ge h
    · have h := hprev i (t j) ⟨(ht j).1.le, hlt⟩ (p j)
      rw [hmark j] at h
      exact (hinc hij).not_gt h
  have htime : Tendsto t atTop (𝓝 T) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      obtain ⟨B, hB⟩ := ((isCompact_Icc (a := 0) (b := a)).prod
        (isCompact_univ (X := M))).image_of_continuousOn (hcont a ha) |>.bddAbove
      filter_upwards [hL.eventually (eventually_gt_atTop B)] with i hi
      by_contra! hti
      have hb : F (t i, p i) ≤ B :=
        hB ⟨(t i, p i), ⟨⟨(ht i).1.le, hti⟩, mem_univ _⟩, rfl⟩
      rw [hmark i] at hb
      exact hi.not_ge hb
    · intro a ha
      exact Eventually.of_forall fun i => (ht i).2.trans ha
  exact ⟨t, p, hmono, htime, fun i => ⟨ht i, hmark i, hmax i, hprev i⟩⟩

end HamiltonChapter

namespace HamiltonChapter

open DifferentialGeometry DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.RicciFlow.DimensionThree.PositiveRicci
open DifferentialGeometry.Geometry.Curvature
open Filter Set
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [CompactSpace M]

/-- First hits at prescribed scalar levels supply the v1.0.0 Hamilton blow-up
package, with the exact requested scales, increasing marked times, and a strict earlier bound. -/
theorem first_hits_supply_hamilton_selection {T : ℝ} (hT : 0 < T)
    {g₀ : SmoothRiemannianMetric I M} (P : HamiltonFiniteTimeFlow (I := I) (M := M) g₀)
    (hD : P.D = RealTimeInterval.closedOpen 0 T hT)
    (hunb : hamiltonScalarBlowup (I := I) P)
    {L : ℕ → ℝ} (hinc : StrictMono L) (hL : Tendsto L atTop atTop) (hpos : 0 < L 0)
    (hstart : ∀ x : M, hamiltonScalar (I := I) P 0 x < L 0) :
    ∃ Q : HamiltonBlowup M, hamiltonBlowupPointSelection (I := I) P Q ∧
      (∀ i, hamiltonBlowupScale (I := I) P Q i = L i) ∧
      StrictMono Q.time ∧ Tendsto Q.time atTop (𝓝 T) ∧
      ∀ i u, u ∈ Ico 0 (Q.time i) → ∀ x : M, hamiltonScalar (I := I) P u x < L i := by
  let F := fun z : ℝ × M => hamiltonScalar (I := I) P z.1 z.2
  have hcont (V : ℝ) (hV : V < T) : ContinuousOn F (Icc 0 V ×ˢ univ) :=
    hamilton_scalar_slab_continuous_on (I := I) hT P hD V hV
  have hvalues (C : ℝ) : ∃ v ∈ Ico 0 T, ∃ x : M, C < F (v, x) := by
    obtain ⟨v, x, hv, hx⟩ := hunb C
    rw [hD] at hv
    exact ⟨v, hv, x, hx⟩
  obtain ⟨t, p, hmono, htT, hrecord⟩ := first_record_sequence hcont hvalues hinc hL hstart
  let Q : HamiltonBlowup M := ⟨p, t⟩
  have hscale (i : ℕ) : hamiltonBlowupScale (I := I) P Q i = L i := (hrecord i).2.1
  have hLpos (i : ℕ) : 0 < L i := hpos.trans_le (hinc.monotone (Nat.zero_le i))
  refine ⟨Q, ?_, hscale, hmono, htT, fun i u hu x => (hrecord i).2.2.2 u hu x⟩
  refine ⟨fun i => (hscale i).symm ▸ hLpos i, fun i => (hrecord i).1.1, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hD]
    exact ⟨(hrecord i).1.1.le, (hrecord i).1.2⟩
  · intro C
    have hprod : Tendsto (fun i => t i * L i) atTop atTop := htT.pos_mul_atTop hT hL
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hprod.eventually_ge_atTop C)
    exact ⟨N, fun i hi => by rw [hscale, mul_comm]; exact hN i hi⟩
  · intro i
    change (hamiltonBlowupScale (I := I) P Q i)⁻¹ *
      F (t i + 0 / hamiltonBlowupScale (I := I) P Q i, p i) = 1
    rw [hscale, zero_div, add_zero, (hrecord i).2.1, inv_mul_cancel₀ (hLpos i).ne']
  · intro i s x hl hr
    rw [hscale] at hl
    change -(L i * t i) ≤ s at hl
    have hl' : -(t i) ≤ s / L i := (le_div_iff₀ (hLpos i)).mpr (by nlinarith [hl])
    have hr' : s / L i ≤ 0 := div_nonpos_of_nonpos_of_nonneg hr (hLpos i).le
    have hu : t i + s / L i ∈ Icc 0 (t i) := ⟨by linarith, by linarith⟩
    have hbound : F (t i + s / L i, x) ≤ L i := by
      rcases hu.2.eq_or_lt with he | hlt
      · rw [he]
        exact (hrecord i).2.2.1 x
      · exact ((hrecord i).2.2.2 _ ⟨hu.1, hlt⟩ x).le
    change (hamiltonBlowupScale (I := I) P Q i)⁻¹ *
      F (t i + s / hamiltonBlowupScale (I := I) P Q i, x) ≤ 1
    rw [hscale, mul_comm, ← div_eq_mul_inv]
    exact (div_le_one (hLpos i)).2 hbound

end HamiltonChapter

namespace HamiltonChapter

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.DimensionThree.PositiveRicci
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The full squared curvature norm is at most three on the entire closed
backward interval of every record, including the marked time. -/
theorem rescaled_curvature_bound (hdim : Module.finrank ℝ E = 3)
    {g₀ : SmoothRiemannianMetric I M} (P : HamiltonFiniteTimeFlow g₀)
    (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection P Q)
    (hric : hamiltonRescaledRicciNonnegative P Q)
    (i : ℕ) (s : ℝ) (x : M)
    (hl : -(hamiltonBlowupScale P Q i * Q.time i) ≤ s) (hr : s ≤ 0) :
    let S := hamiltonRescaledSolution P Q hsel i
    normSq0S (S.metric s) x 4 (S.rm04 s x) ≤ 3 := by
  let q := hamiltonBlowupScale P Q i
  let t := hamiltonRescaledTime P Q i s
  have hq : 0 < q := hsel.1 i
  have hnonneg : RicciNonnegAt (metricRicciAt (P.S.metric t) x) :=
    fun v => hric i s x v hl hr
  obtain ⟨hR, hRm⟩ := curvature_bound (P.S.metric t) x hdim hnonneg
  have hupper : metricScalarAt (P.S.metric t) x ≤ q := by
    have h := hsel.2.2.2.2.2 i s x hl hr
    change q⁻¹ * metricScalarAt (P.S.metric t) x ≤ 1 at h
    rw [← div_eq_inv_mul] at h
    exact (div_le_one hq).mp h
  have hsquare := pow_le_pow_left₀ hR hupper 2
  refine (parabolicRmNormSq (I := I) P.S (Q.time i) q hq s x).le.trans ?_
  calc
    _ ≤ q⁻¹ ^ 2 * (3 * q ^ 2) :=
      mul_le_mul_of_nonneg_left (hRm.trans (mul_le_mul_of_nonneg_left hsquare (by norm_num))) (sq_nonneg _)
    _ = 3 := by field_simp

end HamiltonChapter

namespace HamiltonChapter

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.DimensionThree.PositiveRicci
open DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.RicciFlow.Perelman.DimensionThree.PositiveRicci
open Filter Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

/-- Hamilton's conclusion via prescribed first hits. The sharp bound supplies the
curvature input for the library's passage from pinching to a round metric. -/
theorem hamilton_via_first_hits
    (hM : isClosedThreeManifold (I := I) (M := M))
    (hpos : admitsPositiveRicci (I := I) (M := M)) :
    admitsConstantPositiveSectionalCurvature (I := I) (M := M) ∧
      isSphericalSpaceForm (I := I) (M := M) := by
  let : I.Boundaryless := hM.2.2.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; norm_num⟩
  let : CompactSpace M := hM.1
  obtain ⟨g₀, hg⟩ := hpos
  obtain ⟨T, hT, P, hD⟩ := exists_hamilton_finite_time_flow_on_closed_open hM g₀ hg
  have hnonneg := hamilton_ricci_nonnegative hT hM hg P hD
  have hunb := hamilton_scalar_blowup hT hM P hD hnonneg
  -- Take heights one unit apart, above every initial value.
  obtain ⟨B, hB⟩ := (isCompact_univ.image (hamilton_initial_scalar_continuous P)).bddAbove
  let L : ℕ → ℝ := fun i => (i : ℝ) + (|B| + 1)
  have hinc : StrictMono L := by
    intro i j hij
    have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    dsimp [L]
    linarith
  have hL : Tendsto L atTop atTop :=
    tendsto_atTop_add_const_right atTop (|B| + 1) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hstart (x : M) : hamiltonScalar P 0 x < L 0 := by
    have hb : hamiltonScalar P 0 x ≤ B := hB ⟨x, mem_univ x, rfl⟩
    simp only [L, Nat.cast_zero, zero_add]
    linarith [le_abs_self B]
  obtain ⟨Q, hsel, _, _, _, _⟩ :=
    first_hits_supply_hamilton_selection hT P hD hunb hinc hL (by dsimp [L]; positivity) hstart
  -- Return the bound to the original units at this same record.
  have hric := hamilton_rescaled_ricci_nonnegative hT hM g₀ hg P hD Q hsel
  have hrm : hamiltonRiemannCurvatureBound P Q := by
    intro i s x hl hr
    let q := hamiltonBlowupScale P Q i
    have hq : 0 < q := hsel.1 i
    let K := hamiltonRiemannNormSq P (hamiltonRescaledTime P Q i s) x
    have hsharp : q⁻¹ ^ 2 * K ≤ 3 :=
      (parabolicRmNormSq (I := I) P.S (Q.time i) q hq s x).symm.le.trans
        (rescaled_curvature_bound hM.2.2.2 P Q hsel hric i s x hl hr)
    calc
      K = q ^ 2 * (q⁻¹ ^ 2 * K) := by field_simp
      _ ≤ q ^ 2 * 3 := mul_le_mul_of_nonneg_left hsharp (sq_nonneg q)
      _ ≤ (100 : ℝ) ^ 2 * q ^ 2 := by nlinarith [sq_nonneg q]
  have hround :=
    hamilton_constant_positive_sectional_curvature_of_pinching
      hT hM P hD Q hsel hrm (hamilton_reference_radius_window P Q hsel)
      (hamilton_scalar_positive hT hM g₀ hg P hD)
      (hamilton_pinching_implies_pinch_estimate hT hM g₀ hg P hD)
  exact ⟨hround, (constant_positive_sectional_curvature_iff_spherical_space_form hM).mp hround⟩

end HamiltonChapter
