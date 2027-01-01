import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicCoordinates.NormalizedTuple
import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicCoordinates.GermRadius

/-! Positivity of both harmonic radii on the original complete manifolds of Section 5. -/

noncomputable section
open Manifold Bundle Set Metric Filter
open scoped Manifold ContDiff ENNReal Topology InnerProductSpace
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  HarmonicRadius
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M]

private theorem exists_local_smooth_inverse {F : M → Coordinates n} {p : M} {U : Set M}
    (hU : IsOpen U) (hp : p ∈ U) (hF : ContMDiffOn (𝓡 n) (𝓡 n) ∞ F U)
    (hD : (mfderiv (𝓡 n) (𝓡 n) F p).IsInvertible) :
    ∃ Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) M (Coordinates n) ∞,
      p ∈ Φ.source ∧ Φ.source ⊆ U ∧ EqOn F Φ Φ.source := by
  have hf1 : ContMDiffAt (𝓡 n) (𝓡 n) 1 F p :=
    (hF.contMDiffAt (hU.mem_nhds hp)).of_le (by exact_mod_cast le_top)
  obtain ⟨P, hpP, hFP⟩ := Coordinates.contMDiffAt_isLocalDiffeomorphAt_of_mfderiv
    (n := 1) le_rfl (by exact_mod_cast (WithTop.one_ne_top : (1 : ℕ∞) ≠ ⊤)) hf1 hD
  let V := U ∩ P.source
  have hV : IsOpen V := hU.inter P.open_source
  have hFV := hF.mono (inter_subset_left (s := U) (t := P.source))
  obtain ⟨Φ, hpΦ, hΦ, heq⟩ := Coordinates.exists_partialDiffeomorph_of_contMDiffOn_infty hV
    (show p ∈ V from ⟨hp, hpP⟩) hFV (by
      intro z hz
      have hloc : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) 1 F z := ⟨P, hz.2, hFP⟩
      have hmd := (hFV.contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by simp)
      exact hmd.isInvertible_mfderiv_iff.mp (hloc.isInvertible_mfderiv (by norm_num)))
  exact ⟨Φ, hpΦ, hΦ.trans inter_subset_left, heq⟩

variable [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Every point in a smooth complete manifold of dimension at least two with
Ricci curvature bounded below has a genuine centered harmonic chart satisfying
(2.10) and the uniform ellipticity bounds 1/2 and 2 on a positive radius. -/
theorem exists_elliptic_harmonic_chart_of_ricciBoundedBelow (hn : 2 ≤ n)
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M)
    {q : ℝ} (hq : 0 ≤ q) (hRic : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * q ^ 2)) :
    ∃ (r : ℝ) (ψ : OpenPartialHomeomorph (Coordinates n) M), IsEllipticChart g (1 / 2) 2 p r ψ := by
  obtain ⟨U, F, T, hU, hp, hF0, hF, hh, hDF, hT⟩ :=
    exists_centered_normalized_harmonic_tuple hn g hg p hq hRic
  obtain ⟨Φ, hpΦ, hΦU, heq⟩ := exists_local_smooth_inverse hU hp hF ⟨T.symm, hDF.symm⟩
  let ψ := Φ.toOpenPartialHomeomorph.symm
  have hΦ0 : Φ p = 0 := (heq hpΦ).symm.trans hF0
  have h0 : 0 ∈ ψ.source := hΦ0 ▸ Φ.toPartialEquiv.map_source hpΦ
  have hψ0 : ψ 0 = p := by
    rw [← hΦ0]; exact Φ.toPartialEquiv.left_inv hpΦ
  have hs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ψ ψ.source := Φ.contMDiffOn_invFun
  have hi : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ψ.symm ψ.target := Φ.contMDiffOn_toFun
  have hloc : (F ∘ ψ) =ᶠ[𝓝 0] id := by
    filter_upwards [ψ.open_source.mem_nhds h0] with z hz
    exact (heq (ψ.map_source hz)).trans (ψ.left_inv hz)
  have hFp := (hF.contMDiffAt (hU.mem_nhds (hψ0 ▸ hp))).mdifferentiableAt (by simp)
  have hΨ := (hs.contMDiffAt (ψ.open_source.mem_nhds h0)).mdifferentiableAt (by simp)
  have hch := ((hFp.hasMFDerivAt.comp 0 hΨ.hasMFDerivAt).mfderiv).symm.trans
    (Filter.EventuallyEq.mfderiv_eq (I := 𝓡 n) (I' := 𝓡 n) hloc)
  have hleft (v : Coordinates n) :
      (mfderiv (𝓡 n) (𝓡 n) ψ 0 v : TangentSpace (𝓡 n) p) = T v := by
    apply T.symm.injective
    rw [T.symm_apply_apply]
    have hv := DFunLike.congr_fun hch v
    rw [mfderiv_id] at hv
    change mfderiv (𝓡 n) (𝓡 n) F (ψ 0) (mfderiv (𝓡 n) (𝓡 n) ψ 0 v) = v at hv
    have hm : (mfderiv (𝓡 n) (𝓡 n) F (ψ 0) : Coordinates n →L[ℝ] Coordinates n) =
        T.symm.toContinuousLinearMap := by rw [hψ0]; exact hDF
    exact (DFunLike.congr_fun hm _).symm.trans hv
  have hcent (i j : Fin n) : coefficient g ψ i j 0 = if i = j then 1 else 0 := by
    change g.inner (ψ 0) _ _ = _
    have hgm : g.inner (ψ 0) = g.inner p := by rw [hψ0]
    rw [hgm, hleft, hleft]
    apply (hT (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).trans
    simp [EuclideanSpace.inner_single_left]
  have hhψ (i : Fin n) (z : M) (hz : z ∈ ψ.target) :
      laplacian (LeviCivita g) g (fun w => ψ.symm w i) z = 0 := by
    let P := (EuclideanSpace.proj i : Coordinates n →L[ℝ] ℝ)
    have h₁ := (P.contDiff.contMDiff.comp_contMDiffOn hi).contMDiffAt (ψ.open_target.mem_nhds hz)
    have h₂ := (P.contDiff.contMDiff.comp_contMDiffOn hF).contMDiffAt (hU.mem_nhds (hΦU hz))
    apply (laplacian_congr_of_eventuallyEq (LeviCivita g) g h₁ h₂ ?_).trans (hh i z (hΦU hz))
    filter_upwards [ψ.open_target.mem_nhds hz] with w hw
    exact congrArg P (heq hw).symm
  obtain ⟨r, hr⟩ := exists_ellipticChart_of_normalized_harmonic_germ g ψ h0 hs hi hhψ hcent
  exact ⟨r, ψ, hψ0 ▸ hr⟩

theorem ellipticHarmonicRadius_pos_of_ricciBoundedBelow (hn : 2 ≤ n)
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M)
    {q : ℝ} (hq : 0 ≤ q) (hRic : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * q ^ 2)) :
    0 < ellipticHarmonicRadius g (1 / 2) 2 p := by
  obtain ⟨r, ψ, hr⟩ := exists_elliptic_harmonic_chart_of_ricciBoundedBelow hn g hg p hq hRic
  exact (ENNReal.ofReal_pos.mpr hr.chart.radius_pos).trans_le
    (show HasEllipticChart g (1 / 2) 2 p r from ⟨ψ, hr⟩).le_radius

theorem harmonicRadius_pos_of_ricciBoundedBelow (hn : 2 ≤ n)
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M)
    {q : ℝ} (hq : 0 ≤ q) (hRic : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * q ^ 2)) :
    0 < harmonicRadius g p :=
  (ellipticHarmonicRadius_pos_of_ricciBoundedBelow hn g hg p hq hRic).trans_le
    (ellipticHarmonicRadius_le _ _ _ _)

end DifferentialGeometry
