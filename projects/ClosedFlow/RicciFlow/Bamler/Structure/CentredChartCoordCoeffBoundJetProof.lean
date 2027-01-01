/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartCoordCoeffBoundAlgebraProof
import RicciFlow.Bamler.Structure.CentredChartCoordEllipticProof
import RicciFlow.Bamler.Structure.ConeLimitChartScalar

/-! # Children (a2-iii-3a) and (a2-iii-3b): jet bounds and a compact set of metric matrices

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`.

* `centredChartCoordInputJetBound` proves `CentredChartCoordInputJetBoundStatement E`: the
  entries of `Gᵢ` and `τᵢ` are the joint reads `lrstRowMetricCoord`, `lrstTimeCoord` along the
  affine slices `x ↦ (x.2, x.1, e_k, e_l)`, `x ↦ (x.2, x.1, e_m)`. The reads are jointly smooth on
  the chart region over `U_N` (`ccb_rowMetric_contDiffAt`, `ccb_rowTime_contDiffAt`), which
  contains the slice of `K` for large `N` (`Dg.exhausts`), so `Dg.joint_metric` and
  `Dg.time_vector` restrict to `C^r` convergence on `K` (`mapCPConvergenceOn_affine_slice`), and
  the derivatives of the smooth limit slice are bounded on `K` (`ccb_slice_eventually_bound`).
* `centredChartCoordMetricCompact` proves `CentredChartCoordMetricCompactStatement E`: a closed
  thickening of the compact set `G^∞(K)` of positive definite matrices inside `{det ≠ 0}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## Generic slice bound -/

/-- **Eventual `C^r` bounds along an affine slice from `C^∞` convergence on compacta.** If
`Φ_k → Φ₀` in `C^∞` on compacta of `S`, the `Φ_k` (`k ≥ N`) are smooth on an open `O`, `Φ₀` is
smooth on an open `O'`, and the slice `Λ x + a` of a compact `K` lies in `S ∩ O ∩ O'`, then the
slices `x ↦ Φ_k (Λ x + a)` are eventually bounded in `C^r` on `K`. -/
theorem ccb_slice_eventually_bound {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {S O O' : Set P} (hO : IsOpen O) (hO' : IsOpen O')
    {Φ : ℕ → P → ℝ} {Φ₀ : P → ℝ} {N : ℕ} (hΦ : ∀ n, N ≤ n → ContDiffOn ℝ ∞ (Φ n) O)
    (hΦ₀ : ContDiffOn ℝ ∞ Φ₀ O') (hconv : MapCInfConvergenceOnCompacts S Φ Φ₀)
    (Λ : X →L[ℝ] P) (hΛ : ‖Λ‖ ≤ 1) (a : P) {K : Set X} (hK : IsCompact K)
    (hKS : ∀ x ∈ K, Λ x + a ∈ S ∩ (O ∩ O')) (r : ℕ) :
    ∃ Cb : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ r (fun y => Φ n (Λ y + a)) x‖ ≤ Cb := by
  have hA : Continuous fun y : X => Λ y + a := Λ.continuous.add continuous_const
  have hS' : IsCompact ((fun y => Λ y + a) '' K) := hK.image hA
  have hS'S : (fun y => Λ y + a) '' K ⊆ S := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hKS y hy).1
  have hc := hconv _ hS' hS'S r
  have hcN : MapCPConvergenceOn ((fun y => Λ y + a) '' K) r (fun n => Φ (n + N)) Φ₀ := by
    intro ε hε
    obtain ⟨k0, hk0⟩ := hc ε hε
    exact ⟨k0, fun n hn => hk0 (n + N) (by omega)⟩
  have hsl := ChartScalar.mapCPConvergenceOn_affine_slice (hO.inter hO')
    (F := fun n => Φ (n + N)) (D := K)
    (fun n => ((hΦ (n + N) (by omega)).mono inter_subset_left).of_le (ccb_nat_le_infty r))
    ((hΦ₀.mono inter_subset_right).of_le (ccb_nat_le_infty r)) Λ hΛ a
    (fun y hy => ⟨mem_image_of_mem (fun y => Λ y + a) hy, (hKS y hy).2⟩) hcN
  obtain ⟨k0, hk0⟩ := hsl 1 one_pos
  have hU : IsOpen ((fun y => Λ y + a) ⁻¹' O') := hO'.preimage hA
  have hg₀ : ContDiffOn ℝ ∞ (fun y => Φ₀ (Λ y + a)) ((fun y => Λ y + a) ⁻¹' O') :=
    hΦ₀.comp (Λ.contDiff.add contDiff_const).contDiffOn fun y hy => hy
  have hcont : ContinuousOn (fun y => iteratedFDeriv ℝ r (fun y => Φ₀ (Λ y + a)) y)
      ((fun y => Λ y + a) ⁻¹' O') :=
    (hg₀.continuousOn_iteratedFDerivWithin (m := r) (ccb_nat_le_infty r)
      hU.uniqueDiffOn).congr fun y hy => (iteratedFDerivWithin_of_isOpen r hU hy).symm
  have hKU : K ⊆ (fun y => Λ y + a) ⁻¹' O' := fun y hy => (hKS y hy).2.2
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hcont.mono hKU)
  refine ⟨1 + B, ?_⟩
  filter_upwards [eventually_ge_atTop (k0 + N)] with n hn x hx
  have h1 := hk0 (n - N) (by omega) r le_rfl x hx
  simp only [mapDerivNorm] at h1
  rw [Nat.sub_add_cancel (by omega : N ≤ n)] at h1
  have hxO : Λ x + a ∈ O := (hKS x hx).2.1
  have hgn : ContDiffAt ℝ r (fun y => Φ n (Λ y + a)) x :=
    (((hΦ n (by omega)).contDiffAt (hO.mem_nhds hxO)).of_le (ccb_nat_le_infty r)).comp x
      (Λ.contDiff.add contDiff_const).contDiffAt
  have hg0 : ContDiffAt ℝ r (fun y => Φ₀ (Λ y + a)) x :=
    (hg₀.contDiffAt (hU.mem_nhds (hKU hx))).of_le (ccb_nat_le_infty r)
  have hsplit : (fun y => Φ n (Λ y + a)) =
      (fun y => Φ n (Λ y + a) - Φ₀ (Λ y + a)) + fun y => Φ₀ (Λ y + a) := by
    funext y
    simp only [Pi.add_apply, sub_add_cancel]
  rw [hsplit, iteratedFDeriv_add_apply (hgn.sub hg0) hg0]
  exact (norm_add_le _ _).trans (add_le_add h1 (hB x hx))

/-! ## Chart regions -/

section Region

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The chart region over an open set is open. -/
theorem ccb_isOpen_lrstChartRegion (c : F.RegularChart)
    (ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) {β : Type*}
    [TopologicalSpace β] {S : Set F.SpaceTime} (hS : IsOpen S) :
    IsOpen (lrstChartRegion (β := β) c ch S) :=
  (isOpen_lrstChartRegion₀ c ch hS).preimage
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

/-- A point of `ch.target × (a, b)` whose window point lies in `S` gives points of the chart
region over `S`. -/
theorem ccb_mem_region (c : F.RegularChart) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ interior c.times)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))} {β : Type*}
    {S : Set F.SpaceTime} {x : EuclideanSpace ℝ (Fin c.dim) × ℝ}
    (hx : x ∈ ch.target ×ˢ Ioo a b) (hS : stChartWindowPoint c hab hsub (ch.symm x.1, x.2) ∈ S)
    (v : β) : ((x.2, x.1, v) : ℝ × EuclideanSpace ℝ (Fin c.dim) × β) ∈ lrstChartRegion c ch S := by
  have hIcc : x.2 ∈ Icc a b := Ioo_subset_Icc_self hx.2
  refine ⟨hsub hIcc, hx.1, fun h => ?_⟩
  have he : stChartWindowTime c hab hsub x.2 = ⟨x.2, h⟩ :=
    Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub hIcc)
  rw [show stChartWindowPoint c hab hsub (ch.symm x.1, x.2) =
    c.toSpaceTime (ch.symm x.1, ⟨x.2, h⟩) from
      congrArg (fun t => c.toSpaceTime (ch.symm x.1, t)) he] at hS
  exact hS

/-- **The chart Gram matrix is invertible** (`c.metric s` is Riemannian, `dch⁻¹` injective). -/
theorem ccb_chartGram_det_ne_zero (c : F.RegularChart)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {x : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hxt : x.1 ∈ ch.target) :
    (Matrix.of fun k l : Fin c.dim => lrstChartMetricCoord c ch
      (x.2, x.1, EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single l (1 : ℝ))).det ≠ 0 := by
  classical
  set G : Matrix (Fin c.dim) (Fin c.dim) ℝ := Matrix.of fun k l : Fin c.dim =>
    lrstChartMetricCoord c ch
      (x.2, x.1, EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single l (1 : ℝ)) with hG
  intro h0
  obtain ⟨v, hv, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hquad : ∑ a', ∑ b', v a' * G a' b' * v b' = ∑ a', v a' * G.mulVec v a' := by
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b' _ => by ring
  have hq0 : ∑ a', ∑ b', v a' * G a' b' * v b' = 0 := by
    rw [hquad, hGv]
    simp
  have hinj : Function.Injective (mfderiv (𝓡 c.dim) (𝓡 c.dim) ch.symm x.1) :=
    (mdifferentiable_of_mem_atlas (I := 𝓡 c.dim) hch).symm.mfderiv_injective
      (by simpa using hxt)
  have hq := lrgcsp_gram_quad ((c.metric x.2).inner (ch.symm x.1))
    (mfderiv (𝓡 c.dim) (𝓡 c.dim) ch.symm x.1) (fun k => EuclideanSpace.single k (1 : ℝ)) v
  have hw : (∑ k, v k • EuclideanSpace.single k (1 : ℝ)) ≠ 0 := by
    intro hz
    have hz' : ∀ k, v k = 0 := Fintype.linearIndependent_iff.1
      (EuclideanSpace.basisFun (Fin c.dim) ℝ).toBasis.linearIndependent v
      (by simpa [EuclideanSpace.basisFun_apply] using hz)
    exact hv (funext hz')
  have hLw : mfderiv (𝓡 c.dim) (𝓡 c.dim) ch.symm x.1
      (∑ k, v k • EuclideanSpace.single k (1 : ℝ)) ≠ 0 := fun hz =>
    hw (hinj (hz.trans (map_zero _).symm))
  have hpos := (c.metric x.2).pos (ch.symm x.1) _ hLw
  have hpos' : 0 < ∑ a', ∑ b', v a' * G a' b' * v b' := by
    simp only [hG, Matrix.of_apply, lrstChartMetricCoord]
    rw [hq]
    exact hpos
  rw [hq0] at hpos'
  exact lt_irrefl _ hpos'

end Region

/-! ## Joint smoothness of the reads -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Joint

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))} {M : ℕ}
  {hI : ∀ o, (limitRowWindow Z φ R M (-1) o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M (-1) o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M (-1))}

/-- On the chart region over `U_n` the read is smooth and the row time regular. -/
theorem ccb_read_setup (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M (-1) hI hIn hcompat id)
    (c : R.flow.RegularChart)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (n : ℕ)
    {p : ℝ × EuclideanSpace ℝ (Fin c.dim)} (hp : p ∈ lrstChartRegion₀ c ch (Dg.domain n)) :
    ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
        (lrstRead (Dg.map n) (Z (φ n)).p c ch) p ∧
      (Z (φ n)).T + p.1 ∈ Ioo (splittingStart (Z (φ n)).T (Z (φ n)).tolerance 1) (Z (φ n)).T := by
  have hO := isOpen_lrstChartRegion₀ c ch (Dg.domain_open n)
  refine ⟨(Dg.joint_smooth c n ch hch _ hp).contMDiffAt (hO.mem_nhds hp), ?_⟩
  have hσ : p.1 ∈ Ioo (-1 : ℝ) 0 := by
    obtain ⟨hsw, -⟩ := Dg.domain_subset n (hp.2.2 (interior_subset hp.1))
    simpa only [RegularChart.toSpaceTime_time] using hsw
  have htol := (Z (φ n)).tolerance_mem
  have hinv : 1 < (Z (φ n)).tolerance⁻¹ := (one_lt_inv₀ htol.1).2 htol.2
  simp only [splittingStart, one_pow, mul_one, mem_Ioo]
  constructor <;> linarith [hσ.1, hσ.2]

/-- **The row metric reads are jointly smooth on the chart region over `U_n`.** -/
theorem ccb_rowMetric_contDiffAt
    (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M (-1) hI hIn hcompat id)
    (c : R.flow.RegularChart)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (n : ℕ)
    {q : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim)}
    (hq : q ∈ lrstChartRegion c ch (Dg.domain n)) :
    ContDiffAt ℝ ∞ (lrstRowMetricCoord (Z (φ n)).S.base.metric (Z (φ n)).T (Dg.map n) c ch) q := by
  obtain ⟨hF, htime⟩ := ccb_read_setup Dg c hch n (p := (q.1, q.2.1)) hq
  have hB := contDiffAt_pullbackMetricCoefficients_partial
    (Z (φ n)).isSolutionOn.smoothMetric isOpen_Ioo (Z (φ n)).regularSlab (Z (φ n)).T hF htime
  have hcomp := ((hB.comp q (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
    ).clm_apply (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt).clm_apply
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  refine hcomp.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) in 𝓝 q, x.1 ∈ interior c.times :=
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hq.1)
  filter_upwards [hev] with x hx
  have hx' : x.1 ∈ c.times := interior_subset hx
  simp only [lrstRowMetricCoord, hx', ↓reduceDIte, Function.comp_apply,
    pullbackMetricCoefficients_apply, lrstRead_slice_eq _ _ c ch hx']
  rfl

/-- **The row time reads are jointly smooth on the chart region over `U_n`.** -/
theorem ccb_rowTime_contDiffAt
    (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M (-1) hI hIn hcompat id)
    (c : R.flow.RegularChart)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (n : ℕ)
    {q : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)}
    (hq : q ∈ lrstChartRegion c ch (Dg.domain n)) :
    ContDiffAt ℝ ∞
      (lrstTimeCoord (Z (φ n)).S.base.metric (Z (φ n)).T (Dg.map n) (Z (φ n)).p c ch) q := by
  obtain ⟨hF, htime⟩ := ccb_read_setup Dg c hch n (p := (q.1, q.2.1)) hq
  have hB := ccps_contDiffAt_timeCoefficients
    (Z (φ n)).isSolutionOn.smoothMetric isOpen_Ioo (Z (φ n)).regularSlab (Z (φ n)).T hF htime
  exact ((hB.comp q (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt).clm_apply
    (contDiffAt_const (c := (1 : ℝ)))).clm_apply (contDiff_snd.comp contDiff_snd).contDiffAt

end Joint

/-! ## Child (a2-iii-3a) -/

/-- **Child (a2-iii-3a), proved.** See the module docstring. -/
theorem centredChartCoordInputJetBound : CentredChartCoordInputJetBoundStatement.{u} E := by
  intro _ Y Z htol φ R C hlim M hS hI hIn hcompat Dg c a b hab hsub hwin ch hch K hK hKU r
  classical
  set P : EuclideanSpace ℝ (Fin c.dim) × ℝ → R.flow.SpaceTime :=
    fun x => stChartWindowPoint c hab hsub (ch.symm x.1, x.2) with hP
  have hPc : ContinuousOn P (ch.target ×ˢ Ioo a b) :=
    (continuous_stChartWindowPoint c hab hsub).comp_continuousOn
      ((ch.continuousOn_symm.comp continuous_fst.continuousOn fun x hx => hx.1).prodMk
        continuous_snd.continuousOn)
  have hSs : P '' K ⊆ limitRowStar Z φ R C M (-1) hI hIn hcompat := by
    rintro _ ⟨x, -, rfl⟩
    have ht := (projIcc a b hab x.2).2
    exact mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
      (c.isRegularPoint (ch.symm x.1, stChartWindowTime c hab hsub x.2)
        (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hsub ht)))) (hwin ht)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Dg.exhausts _ (hK.image_of_continuousOn (hPc.mono hKU)) hSs)
  have hdomN : ∀ x ∈ K, P x ∈ Dg.domain N := fun x hx => hN N le_rfl (mem_image_of_mem P hx)
  have hstar : ∀ x ∈ K, P x ∈ limitRowStar Z φ R C M (-1) hI hIn hcompat :=
    fun x hx => hSs (mem_image_of_mem P hx)
  have hmono : ∀ {β : Type} (n : ℕ), N ≤ n →
      lrstChartRegion (β := β) c ch (Dg.domain N) ⊆ lrstChartRegion c ch (Dg.domain n) :=
    fun n hn q hq => ⟨hq.1, hq.2.1, fun h => Dg.domain_mono hn (hq.2.2 h)⟩
  -- the metric entries
  have hmet : ∀ k l : Fin c.dim, ∃ Cb : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ r (fun x => ccpMetric Z φ Dg.map c ch i x k l) x‖ ≤ Cb := by
    intro k l
    let Λ : (EuclideanSpace ℝ (Fin c.dim) × ℝ) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) :=
      (ContinuousLinearMap.snd ℝ _ ℝ).prod ((ContinuousLinearMap.fst ℝ _ ℝ).prod 0)
    let a0 : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) :=
      (0, 0, EuclideanSpace.single k 1, EuclideanSpace.single l 1)
    have hΛx : ∀ y, Λ y = (y.2, y.1, 0) := fun y => rfl
    have hΛa : ∀ y : EuclideanSpace ℝ (Fin c.dim) × ℝ,
        Λ y + a0 = (y.2, y.1, EuclideanSpace.single k 1, EuclideanSpace.single l 1) := by
      intro y
      rw [hΛx]
      simp only [a0, Prod.mk_add_mk, add_zero, zero_add]
    have hΛ : ‖Λ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
      rw [hΛx, one_mul, Prod.norm_mk, Prod.norm_mk, norm_zero, max_le_iff, max_le_iff]
      exact ⟨norm_snd_le y, norm_fst_le y, norm_nonneg y⟩
    obtain ⟨Cb, hCb⟩ := ccb_slice_eventually_bound
      (S := lrstChartRegion c ch (limitRowStar Z φ R C M (-1) hI hIn hcompat))
      (O := lrstChartRegion c ch (Dg.domain N))
      (O' := interior c.times ×ˢ (ch.target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim)))))
      (Φ := fun n => lrstRowMetricCoord (Z (φ n)).S.base.metric (Z (φ n)).T (Dg.map n) c ch)
      (Φ₀ := lrstChartMetricCoord c ch) (N := N)
      (ccb_isOpen_lrstChartRegion c ch (Dg.domain_open N))
      (isOpen_interior.prod (ch.open_target.prod isOpen_univ))
      (fun n hn q hq => (ccb_rowMetric_contDiffAt Dg c hch n (hmono n hn hq)).contDiffWithinAt)
      (fun q hq => (lrgt_contDiffAt_chartMetricCoord c hch hq.1 hq.2.1).contDiffWithinAt)
      (Dg.joint_metric c ch hch) Λ hΛ a0 hK (fun x hx => by
        rw [hΛa]
        exact ⟨ccb_mem_region c hab hsub (hKU hx) (hstar x hx) _,
          ccb_mem_region c hab hsub (hKU hx) (hdomN x hx) _,
          hsub (Ioo_subset_Icc_self (hKU hx).2), (hKU hx).1, mem_univ _⟩) r
    refine ⟨Cb, hCb.mono fun i hi x hx => ?_⟩
    have hfun : (fun y => lrstRowMetricCoord (Z (φ i)).S.base.metric (Z (φ i)).T (Dg.map i) c ch
        (Λ y + a0)) = fun x => ccpMetric Z φ Dg.map c ch i x k l := by
      funext y
      rw [hΛa]
      rfl
    rw [← hfun]
    exact hi x hx
  -- the time coefficients
  have htime : ∀ m : Fin c.dim, ∃ Cb : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ r (fun x => ccpTime Z φ Dg.map c ch i x m) x‖ ≤ Cb := by
    intro m
    let Λ : (EuclideanSpace ℝ (Fin c.dim) × ℝ) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim)) :=
      (ContinuousLinearMap.snd ℝ _ ℝ).prod ((ContinuousLinearMap.fst ℝ _ ℝ).prod 0)
    let a0 : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) :=
      (0, 0, EuclideanSpace.single m 1)
    have hΛx : ∀ y, Λ y = (y.2, y.1, 0) := fun y => rfl
    have hΛa : ∀ y : EuclideanSpace ℝ (Fin c.dim) × ℝ,
        Λ y + a0 = (y.2, y.1, EuclideanSpace.single m 1) := by
      intro y
      rw [hΛx]
      simp only [a0, Prod.mk_add_mk, add_zero, zero_add]
    have hΛ : ‖Λ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
      rw [hΛx, one_mul, Prod.norm_mk, Prod.norm_mk, norm_zero, max_le_iff, max_le_iff]
      exact ⟨norm_snd_le y, norm_fst_le y, norm_nonneg y⟩
    obtain ⟨Cb, hCb⟩ := ccb_slice_eventually_bound
      (S := lrstChartRegion c ch (limitRowStar Z φ R C M (-1) hI hIn hcompat))
      (O := lrstChartRegion c ch (Dg.domain N)) (O' := univ)
      (Φ := fun n => lrstTimeCoord (Z (φ n)).S.base.metric (Z (φ n)).T (Dg.map n) (Z (φ n)).p
        c ch)
      (Φ₀ := fun _ => 0) (N := N)
      (ccb_isOpen_lrstChartRegion c ch (Dg.domain_open N)) isOpen_univ
      (fun n hn q hq => (ccb_rowTime_contDiffAt Dg c hch n (hmono n hn hq)).contDiffWithinAt)
      contDiffOn_const (Dg.time_vector c ch hch) Λ hΛ a0 hK (fun x hx => by
        rw [hΛa]
        exact ⟨ccb_mem_region c hab hsub (hKU hx) (hstar x hx) _,
          ccb_mem_region c hab hsub (hKU hx) (hdomN x hx) _, mem_univ _⟩) r
    refine ⟨Cb, hCb.mono fun i hi x hx => ?_⟩
    have hfun : (fun y => lrstTimeCoord (Z (φ i)).S.base.metric (Z (φ i)).T (Dg.map i)
        (Z (φ i)).p c ch (Λ y + a0)) = fun x => ccpTime Z φ Dg.map c ch i x m := by
      funext y
      rw [hΛa]
      rfl
    rw [← hfun]
    exact hi x hx
  -- a common constant
  choose Cm hCm using hmet
  choose Ct hCt using htime
  refine ⟨∑ p : Fin c.dim × Fin c.dim, |Cm p.1 p.2| + ∑ m, |Ct m|, ?_⟩
  have h1 : ∀ᶠ i in atTop, ∀ p : Fin c.dim × Fin c.dim, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ r (fun x => ccpMetric Z φ Dg.map c ch i x p.1 p.2) x‖ ≤ Cm p.1 p.2 :=
    eventually_all.2 fun p => hCm p.1 p.2
  have h2 : ∀ᶠ i in atTop, ∀ m, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ r (fun x => ccpTime Z φ Dg.map c ch i x m) x‖ ≤ Ct m :=
    eventually_all.2 hCt
  filter_upwards [h1, h2] with i hi1 hi2 x hx
  refine ⟨fun k l => (hi1 (k, l) x hx).trans ?_, fun m => (hi2 m x hx).trans ?_⟩
  · exact (le_abs_self _).trans ((Finset.single_le_sum
      (f := fun p : Fin c.dim × Fin c.dim => |Cm p.1 p.2|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (k, l))).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  · exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun m => |Ct m|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ m)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)))

/-! ## Child (a2-iii-3b) -/

/-- **Child (a2-iii-3b), proved.** See the module docstring. -/
theorem centredChartCoordMetricCompact : CentredChartCoordMetricCompactStatement.{u} E := by
  intro _ Y Z htol φ R C hlim M hS hI hIn hcompat Dg c a b hab hsub hwin ch hch K hK hKU
  classical
  -- the points `(s, x₁, v, w)` lie in the chart region over `ℛ*`
  have hreg : ∀ x ∈ K, ∀ v w : EuclideanSpace ℝ (Fin c.dim),
      ((x.2, x.1, v, w) : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim)) ∈
        lrstChartRegion c ch (limitRowStar Z φ R C M (-1) hI hIn hcompat) := by
    intro x hx v w
    have hx' := hKU hx
    have hIcc : x.2 ∈ Icc a b := Ioo_subset_Icc_self hx'.2
    refine ⟨hsub hIcc, hx'.1, fun h => ?_⟩
    exact mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
      (c.isRegularPoint (ch.symm x.1, ⟨x.2, h⟩)
        (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hsub hIcc)))) (hwin hIcc)
  -- the limit Gram matrices
  let Ginf : EuclideanSpace ℝ (Fin c.dim) × ℝ → Fin c.dim → Fin c.dim → ℝ := fun x k l =>
    lrstChartMetricCoord c ch (x.2, x.1, EuclideanSpace.single k 1, EuclideanSpace.single l 1)
  have hGc : ContinuousOn Ginf K := by
    refine continuousOn_pi.2 fun k => continuousOn_pi.2 fun l => ?_
    intro x hx
    have hx' := hKU hx
    have hca := lrgt_contDiffAt_chartMetricCoord c hch
      (x := (x.2, x.1, EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single l (1 : ℝ)))
      (hsub (Ioo_subset_Icc_self hx'.2)) hx'.1
    let fk : EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) :=
      fun x => (x.2, x.1, EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single l (1 : ℝ))
    have hf : Continuous fk := by fun_prop
    exact (ContinuousAt.comp (f := fk) hca.continuousAt hf.continuousAt).continuousWithinAt
  -- the limit Gram matrices are invertible
  have hdet : ∀ x ∈ K, (Matrix.of (Ginf x)).det ≠ 0 := fun x hx =>
    ccb_chartGram_det_ne_zero c hch (hKU hx).1
  -- a closed thickening inside the invertible matrices
  have hGK : IsCompact (Ginf '' K) := hK.image_of_continuousOn hGc
  have hUo : IsOpen {G : Fin c.dim → Fin c.dim → ℝ | (Matrix.of G).det ≠ 0} :=
    isOpen_ne_fun (continuous_matrix (f := fun G : Fin c.dim → Fin c.dim → ℝ => Matrix.of G)
      fun a' b' => continuous_apply_apply a' b').matrix_det
      continuous_const
  have hGU : Ginf '' K ⊆ {G : Fin c.dim → Fin c.dim → ℝ | (Matrix.of G).det ≠ 0} := by
    rintro _ ⟨x, hx, rfl⟩
    exact hdet x hx
  obtain ⟨ε, hε, hεU⟩ := hGK.exists_cthickening_subset_open hUo hGU
  -- uniform closeness of the entries
  have hclose : ∀ᶠ i in atTop, ∀ k l, ∀ x ∈ K,
      |ccpMetric Z φ Dg.map c ch i x k l - Ginf x k l| ≤ ε := by
    refine eventually_all.2 fun k => eventually_all.2 fun l => ?_
    let f : EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) :=
      fun x => (x.2, x.1, EuclideanSpace.single k 1, EuclideanSpace.single l 1)
    have hf : Continuous f := by fun_prop
    obtain ⟨k0, hk0⟩ := Dg.joint_metric c ch hch (f '' K) (hK.image hf)
      (by rintro _ ⟨x, hx, rfl⟩; exact hreg x hx _ _) 0 ε hε
    refine eventually_atTop.2 ⟨k0, fun i hi x hx => ?_⟩
    have h0 := hk0 i hi 0 le_rfl (f x) (mem_image_of_mem f hx)
    rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    exact h0
  let ofM : (Fin c.dim → Fin c.dim → ℝ) → Matrix (Fin c.dim) (Fin c.dim) ℝ :=
    fun G => Matrix.of G
  have hofc : Continuous ofM := continuous_matrix fun a' b' => continuous_apply_apply a' b'
  refine ⟨ofM '' Metric.cthickening ε (Ginf '' K), hGK.cthickening.image hofc, ?_, ?_⟩
  · rintro _ ⟨G, hG, rfl⟩
    exact hεU hG
  filter_upwards [hclose] with i hi x hx
  refine ⟨fun k l => ccpMetric Z φ Dg.map c ch i x k l, ?_, rfl⟩
  refine Metric.mem_cthickening_of_dist_le _ (Ginf x) ε (Ginf '' K)
    (mem_image_of_mem Ginf hx) ?_
  refine (dist_pi_le_iff hε.le).2 fun k => (dist_pi_le_iff hε.le).2 fun l => ?_
  rw [Real.dist_eq]
  exact hi k l x hx

/-! ## Child (a2-iii-3), closed -/

/-- **Child (a2-iii-3), proved**: `CentredChartCoordCoeffBoundStatement` from its three proved
children. -/
theorem centredChartCoordCoeffBound : CentredChartCoordCoeffBoundStatement.{u} E :=
  centredChartCoordCoeffBound_of_children centredChartCoordInputJetBound
    centredChartCoordMetricCompact centredChartCoordCoeffAlgebra

end RicciFlow.Bamler.Structure
