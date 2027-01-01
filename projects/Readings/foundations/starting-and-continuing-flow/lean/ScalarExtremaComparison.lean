/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.FiniteTime.Solution
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Blowup

/-! # Spatial extrema of scalar curvature on a compact Ricci flow

On any regular closed time interval, scalar curvature retains every initial lower
bound. On a positive-scalar flow the reciprocal has affine barriers at its
spatial extrema. The argument takes a maximum on a compact cylinder, so it
requires no differentiable choice of a moving extremum.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Set Filter
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

/-- At a maximum of the tilted function in space-time, the left time derivative
is nonnegative. Strictly tilting down in time excludes a new maximum. -/
private theorem max_bound_of_spatial_max_deriv {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {a b B : ℝ} (hab : a ≤ b) (u : ℝ → X → ℝ)
    (hcont : ContinuousOn (fun p : ℝ × X => u p.1 p.2) (Icc a b ×ˢ univ))
    (hderiv : ∀ t ∈ Ioc a b, ∀ x : X, (∀ y : X, u t y ≤ u t x) →
      ∃ v ≤ 0, HasDerivAt (fun q => u q x) v t)
    (hinit : ∀ x : X, u a x ≤ B) : ∀ x : X, u b x ≤ B := by
  intro y
  rcases hab.eq_or_lt with rfl | hab
  · exact hinit y
  by_contra! hbad
  let e := (u b y - B) / (2 * (b - a))
  have hd : 0 < 2 * (b - a) := by linarith
  have he : 0 < e := div_pos (sub_pos.mpr hbad) hd
  have htilt : e * (2 * (b - a)) = u b y - B := div_mul_cancel₀ _ hd.ne'
  let F (p : ℝ × X) := u p.1 p.2 - e * (p.1 - a)
  have hc : ContinuousOn F (Icc a b ×ˢ univ) :=
    hcont.sub (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn
  obtain ⟨⟨q, x⟩, hmem, hmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    (show (Icc a b ×ˢ (univ : Set X)).Nonempty from ⟨(b,y), ⟨hab.le, le_rfl⟩, trivial⟩) hc
  have htest : F (b, y) ≤ F (q, x) := hmax ⟨⟨hab.le, le_rfl⟩, trivial⟩
  have ha : a < q := by
    by_contra! h
    have hqa := le_antisymm h hmem.1.1
    subst q
    dsimp only [F] at htest
    nlinarith only [htest, htilt, hinit x, hbad]
  have hx (z : X) : u q z ≤ u q x :=
    (sub_le_sub_iff_right (e * (q - a))).mp (hmax (show (q,z) ∈ Icc a b ×ˢ univ from
      ⟨hmem.1, trivial⟩))
  obtain ⟨v, hv, h⟩ := hderiv q ⟨ha, hmem.1.2⟩ x hx
  let ψ (z : ℝ) := F (z + a, x)
  have htop : IsMaxOn ψ (Icc 0 (b-a)) (q-a) := by
    intro z hz
    change F (z+a,x) ≤ F (q-a+a,x)
    rw [sub_add_cancel]
    exact hmax ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, trivial⟩
  have hq' : q-a ∈ Icc 0 (b-a) := ⟨by linarith, by linarith [hmem.1.2]⟩
  have hnonneg := derivWithin_nonneg_at_Icc_max_of_pos htop.isLocalMaxOn hq' (sub_pos.mpr ha)
  have hder : HasDerivAt ψ (v-e) (q-a) := by
    have hφ := h.sub (((hasDerivAt_id q).sub_const a).const_mul e)
    have hadd := (hasDerivAt_id (q-a)).add_const a
    have hφ' := (show HasDerivAt (fun t => u t x - e * (t-a)) (v-e) (q-a+a) by
      simpa [Pi.sub_def, id_eq] using hφ)
    simpa [ψ, F, Function.comp_def, id_eq] using hφ'.comp (q-a) hadd
  have hval := hder.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by linarith) _ hq')
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)

omit [CompactSpace M] in
private theorem scalar_laplacian_nonneg_at_min (t : ℝ) {x : M}
    (hmin : ∀ y, S.scalar t x ≤ S.scalar t y) :
    0 ≤ laplacianAt (flowG S) t (S.scalar t) x := by
  have hf := scalarSmoothOfSolution (I := I) S t
  apply laplacian_nonnegative_at_spatial_min_family (I := I) (flowG S) t
  · exact Filter.Eventually.of_forall hmin
  · exact hf.mdifferentiable (by simp) x
  · exact Filter.Eventually.of_forall (hf.mdifferentiable (by simp))
  · exact gradientFun_mdiffAt (I := I) ((flowG S).metric t) hf x

include hS in
/-- A scalar floor on one regular slice persists on every later slice of the
chosen compact regular time interval. The floor may be any real number. -/
theorem SolutionOn.scalar_lower_bound_persists {s t c : ℝ} (hst : s ≤ t)
    (hslab : Icc s t ⊆ D.regular) (hinit : ∀ x, c ≤ S.scalar s x) :
    ∀ x, c ≤ S.scalar t x := by
  have hc := hS.scalarCont.mono (Set.prod_mono
    (fun q hq => D.regular_subset (hslab hq)) (Set.Subset.rfl (s := (univ : Set M))))
  have hb := max_bound_of_spatial_max_deriv (B := -c) hst (fun q x => -S.scalar q x) hc.neg
    (by
      intro q hq x hx
      have hr := hslab ⟨hq.1.le, hq.2⟩
      have hd := (scalarEvolution_of_isSolution S hS (flowG S) (fun _ => rfl) (fun _ => rfl)
        ⟨q, hr⟩ x).hasDerivAt (D.regular_mem_nhds hr)
      have hl := scalar_laplacian_nonneg_at_min S q (fun y => neg_le_neg_iff.mp (hx y))
      refine ⟨_, ?_, hd.neg⟩
      exact neg_nonpos.mpr (add_nonneg hl (mul_nonneg zero_le_two (normSq0S_nonneg ..))))
    (fun y => neg_le_neg (hinit y))
  exact fun x => neg_le_neg_iff.mp (hb x)
-- End of SolutionOn.scalar_lower_bound_persists

include hS in
/-- Compare the reciprocal scalar with two affine functions, starting on any regular
slice. The hypotheses bound the reaction term, with no assumption on the Laplacian. -/
theorem SolutionOn.reciprocal_scalar_bounds {s t m U α β : ℝ} (hst : s ≤ t)
    (hslab : Icc s t ⊆ D.regular) (hm : 0 < m) (hU : 0 < U)
    (hinit : ∀ x : M, m ≤ S.scalar s x ∧ S.scalar s x ≤ U)
    (hreact : ∀ q ∈ Icc s t, ∀ x : M, α * S.scalar q x ^ 2 ≤ 2 * ricciNorm S q x ∧
      2 * ricciNorm S q x ≤ β * S.scalar q x ^ 2) :
    ∀ x : M, U⁻¹ - β * (t-s) ≤ (S.scalar t x)⁻¹ ∧
      (S.scalar t x)⁻¹ ≤ m⁻¹ - α * (t-s) := by
  have hpos (q : ℝ) (hq : q ∈ Icc s t) (z : M) : 0 < S.scalar q z :=
    hm.trans_le (S.scalar_lower_bound_persists hS hq.1
      (fun _ h => hslab ⟨h.1, h.2.trans hq.2⟩) (fun y => (hinit y).1) z)
  have hc : ContinuousOn (fun p : ℝ × M => (S.scalar p.1 p.2)⁻¹) (Icc s t ×ˢ univ) :=
    (hS.scalarCont.mono (Set.prod_mono (fun _ h => D.regular_subset (hslab h))
      (Set.Subset.rfl (s := (univ : Set M))))).inv₀ (fun p hp => (hpos p.1 hp.1 p.2).ne')
  let L (q : ℝ) (z : M) := laplacianAt (flowG S) q (S.scalar q) z
  have hd (q : ℝ) (hq : q ∈ Icc s t) (z : M) : HasDerivAt (fun τ => (S.scalar τ z)⁻¹)
      (-(L q z + 2 * ricciNorm S q z) / S.scalar q z ^ 2) q := by
    have h := scalarEvolution_of_isSolution S hS (flowG S) (fun _ => rfl) (fun _ => rfl)
      ⟨q, hslab hq⟩ z
    exact (h.hasDerivAt (D.regular_mem_nhds (hslab hq))).inv (hpos q hq z).ne'
  have low := max_bound_of_spatial_max_deriv (B := -U⁻¹ - β*s) hst
    (fun q z => -(S.scalar q z)⁻¹ - β*q)
    (hc.neg.sub (continuous_const.mul continuous_fst).continuousOn)
    (by
      intro q hq z hz
      have hq' : q ∈ Icc s t := ⟨hq.1.le, hq.2⟩
      have hmax (y : M) : S.scalar q y ≤ S.scalar q z :=
        (inv_le_inv₀ (hpos q hq' z) (hpos q hq' y)).mp
          (neg_le_neg_iff.mp ((sub_le_sub_iff_right _).mp (hz y)))
      have hL : L q z ≤ 0 := laplacianAt_nonpos_at_spatial_max (flowG S) q
        (Filter.Eventually.of_forall hmax) (scalarSmoothOfSolution S q)
      have hr := (hreact q hq' z).2
      refine ⟨-(-(L q z + 2 * ricciNorm S q z) / S.scalar q z ^ 2) - β, ?_, ?_⟩
      · rw [neg_div, neg_neg, sub_nonpos, div_le_iff₀ (sq_pos_of_pos (hpos q hq' z))]
        linarith
      · simpa [Pi.sub_def, Pi.neg_def, id_eq] using
          (hd q hq' z).neg.sub ((hasDerivAt_id q).const_mul β))
    (fun z => sub_le_sub_right
      (neg_le_neg ((inv_le_inv₀ hU (hpos s ⟨le_rfl, hst⟩ z)).mpr (hinit z).2)) _)
  have high := max_bound_of_spatial_max_deriv (B := m⁻¹ + α*s) hst
    (fun q z => (S.scalar q z)⁻¹ + α*q) (hc.add (continuous_const.mul continuous_fst).continuousOn)
    (by
      intro q hq z hz
      have hq' : q ∈ Icc s t := ⟨hq.1.le, hq.2⟩
      have hmin (y : M) : S.scalar q z ≤ S.scalar q y :=
        (inv_le_inv₀ (hpos q hq' y) (hpos q hq' z)).mp
          ((add_le_add_iff_right _).mp (hz y))
      have hL : 0 ≤ L q z := scalar_laplacian_nonneg_at_min S q hmin
      have hr := (hreact q hq' z).1
      refine ⟨-(L q z + 2 * ricciNorm S q z) / S.scalar q z ^ 2 + α, ?_, ?_⟩
      · rw [neg_div]
        have : α ≤ (L q z + 2 * ricciNorm S q z) / S.scalar q z ^ 2 :=
          (le_div_iff₀ (sq_pos_of_pos (hpos q hq' z))).mpr (by linarith)
        linarith
      · simpa [Pi.add_def, id_eq] using (hd q hq' z).add ((hasDerivAt_id q).const_mul α))
    (fun z => add_le_add_left ((inv_le_inv₀ (hpos s ⟨le_rfl, hst⟩ z) hm).mpr (hinit z).1) _)
  intro x
  constructor <;> linarith only [low x, high x]
-- End of SolutionOn.reciprocal_scalar_bounds

namespace HamiltonPositiveRicci

open DifferentialGeometry.Topology.ThreeManifold

variable {T : ℝ} (hT : 0 < T) (hM : isClosedThreeManifold (I := I) (M := M))
  {g₀ : SmoothRiemannianMetric I M} (hpos : positiveRicciMetric g₀)
  (P : HamiltonFiniteTimeFlow (I := I) g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)

omit [I.Boundaryless] [CompactSpace M] in
include hT hM hpos hD in
/-- The two scalar reciprocal barriers constrain the remaining time to a finite
Hamilton singularity. The factor two in the pinching hypothesis is the factor
in the scalar evolution equation. -/
theorem hamilton_remaining_time_of_relative_pinching {s m U η : ℝ} (hs : s ∈ Ioo 0 T)
    (hm : 0 < m) (hU : 0 < U) (hη : 0 ≤ η)
    (hinit : ∀ x : M, m ≤ P.S.scalar s x ∧ P.S.scalar s x ≤ U)
    (hpin : ∀ q ∈ Ico s T, ∀ x : M,
      2 * traceFreeRicciNormSq P.S.scalar (ricciNorm P.S) q x ≤ η * P.S.scalar q x ^ 2) :
    (T-s)*m ≤ 3/2 ∧ 1/(2/3+η) ≤ (T-s)*U := by
  let : I.Boundaryless := hM.2.2.1
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  let β : ℝ := 2/3 + η
  have hβ : 0 < β := by dsimp [β]; linarith
  have hR := hamilton_scalar_positive hT hM g₀ hpos P hD
  have hbounds (q : ℝ) (hq : q ∈ Ico s T) (x : M) :
      U⁻¹ - β*(q-s) ≤ (P.S.scalar q x)⁻¹ ∧
        (P.S.scalar q x)⁻¹ ≤ m⁻¹ - (2/3)*(q-s) := by
    apply P.S.reciprocal_scalar_bounds P.isSmooth.isSolution hq.1 _ hm hU hinit _ x
    · intro u hu
      rw [hD]
      exact ⟨hs.1.trans_le hu.1, hu.2.trans_lt hq.2⟩
    · intro u hu y
      have ht := hamilton_scalar_sq_le_three_ricci_norm_sq hM.2.2.2 P u y
      change 1/3 * P.S.scalar u y ^ 2 ≤ ricciNorm P.S u y at ht
      have hp := hpin u ⟨hu.1, hu.2.trans_lt hq.2⟩ y
      change 2 * (ricciNorm P.S u y - P.S.scalar u y ^ 2 / 3) ≤ η * P.S.scalar u y ^ 2 at hp
      dsimp only [β]
      constructor <;> nlinarith only [ht, hp]
  constructor
  · by_contra! hlate
    let q : ℝ := s + (3/2)/m
    have hq : q ∈ Ico s T := by
      refine ⟨le_add_of_nonneg_right (div_nonneg (by norm_num) hm.le), ?_⟩
      have hlt := (div_lt_iff₀ hm).mpr hlate
      dsimp [q]
      linarith
    let y : M := Classical.choice inferInstance
    have hcar : q ∈ P.D.carrier := hD ▸ ⟨hs.1.le.trans hq.1, hq.2⟩
    have hzero : m⁻¹ - (2/3)*(q-s) = 0 := by
      dsimp only [q]
      field_simp
      ring
    have hp := inv_pos.mpr (hR q hcar y)
    linarith only [hp, (hbounds q hq y).2, hzero]
  · change 1/β ≤ (T-s)*U
    by_contra! hshort
    let d := U⁻¹ - β*(T-s)
    have hd : 0 < d := by
      have hmul := (lt_div_iff₀ hβ).mp hshort
      change 0 < U⁻¹ - β*(T-s)
      rw [inv_eq_one_div, sub_pos, lt_div_iff₀ hU]
      linarith only [show β*(T-s)*U = (T-s)*U*β by ring, hmul]
    have hpre : Icc 0 s ⊆ P.D.carrier := by
      intro q hq
      rw [hD]
      exact ⟨hq.1, hq.2.trans_lt hs.2⟩
    have hc := P.isSmooth.isSolution.scalarCont.mono
      (Set.prod_mono hpre (Set.Subset.rfl (s := (univ : Set M))))
    obtain ⟨B, hB⟩ := ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn hc).bddAbove
    have hblow := hamilton_scalar_blowup hT hM P hD (hamilton_ricci_nonnegative hT hM hpos P hD)
    obtain ⟨q, x, hcar, hlarge⟩ := hblow (max B d⁻¹)
    change max B d⁻¹ < P.S.scalar q x at hlarge
    have hq : q ∈ Ico 0 T := by rwa [hD] at hcar
    by_cases hearly : q ≤ s
    · exact (not_lt_of_ge (hB ⟨(q,x), ⟨⟨hq.1, hearly⟩, trivial⟩, rfl⟩))
        ((le_max_left _ _).trans_lt hlarge)
    · have hfloor : d ≤ (P.S.scalar q x)⁻¹ := by
        have ht := mul_le_mul_of_nonneg_left (sub_le_sub_right hq.2.le s) hβ.le
        exact (sub_le_sub_left ht U⁻¹).trans (hbounds q ⟨le_of_not_ge hearly, hq.2⟩ x).1
      have hub : P.S.scalar q x ≤ d⁻¹ := by
        simpa using (inv_le_inv₀ (inv_pos.mpr (hR q hcar x)) hd).mpr hfloor
      exact (not_lt_of_ge hub) ((le_max_right _ _).trans_lt hlarge)
-- End of hamilton_remaining_time_of_relative_pinching

omit [I.Boundaryless] [CompactSpace M] in
include hT hM hpos hD in
/-- Given any positive tolerance, a sufficiently large scalar floor on the starting
slice alone gives both sharp remaining-time bounds. Hamilton's pinching and the
persistence of that floor supply the reaction bound on the entire remaining flow. -/
theorem hamilton_remaining_time_of_large_scalar_floor {η : ℝ} (hη : 0 < η) :
    ∃ H > 0, ∀ s ∈ Ioo 0 T, ∀ m U : ℝ, H ≤ m →
      (∀ x : M, m ≤ P.S.scalar s x ∧ P.S.scalar s x ≤ U) →
      (T-s)*m ≤ 3/2 ∧ 1/(2/3+η) ≤ (T-s)*U := by
  let : I.Boundaryless := hM.2.2.1
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; norm_num⟩
  obtain ⟨δ, C, hδ, _, _, hratio⟩ := hamilton_pinching_implies_pinch_estimate hT hM g₀ hpos P hD
  have hlim : Tendsto (fun a : ℝ => C * a ^ (-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul (tendsto_rpow_neg_atTop hδ)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hlim.eventually_lt_const (half_pos hη))
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro s hs m U hH hi
  have hm : 0 < m := (zero_lt_one.trans_le (le_max_left _ _)).trans_le hH
  let z : M := Classical.choice inferInstance
  have hU : 0 < U := hm.trans_le ((hi z).1.trans (hi z).2)
  apply hamilton_remaining_time_of_relative_pinching hT hM hpos P hD hs hm hU hη.le hi
  intro q hq x
  have hr (v) (hv : v ∈ Icc s q) : v ∈ P.D.regular := by
    rw [hD]
    exact ⟨hs.1.trans_le hv.1, hv.2.trans_lt hq.2⟩
  have hR := P.S.scalar_lower_bound_persists P.isSmooth.isSolution hq.1 hr (fun y => (hi y).1) x
  have hsmall := hB (P.S.scalar q x) (((le_max_right _ _).trans hH).trans hR)
  have hpin := hratio q (P.D.regular_subset (hr q ⟨hq.1, le_rfl⟩)) x
  have hsq := sq_pos_of_pos (hm.trans_le hR)
  have he := (div_le_iff₀ hsq).mp hpin
  have hs' := mul_le_mul_of_nonneg_right hsmall.le hsq.le
  change traceFreeRicciNormSq P.S.scalar (ricciNorm P.S) q x ≤
    C * P.S.scalar q x ^ (-δ) * P.S.scalar q x ^ 2 at he
  linarith only [he, hs']
-- End of hamilton_remaining_time_of_large_scalar_floor

end HamiltonPositiveRicci

end DifferentialGeometry.PDE.RicciFlow
