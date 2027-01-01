import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.ShellMarks.TransitionBound
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.Regular
import DifferentialGeometry.Topology.Manifold.InverseFunction

/-! A true smooth Cartesian inverse for an arbitrary harmonic body chart crossing a marked neck. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold InnerProductSpace
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
    {Q : RoundSphereQuotient V 3} {p : M} {g : SmoothRiemannianMetric (𝓡 4) M}
    {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}

theorem IsMarkedC1RoundShellApproximation.cartesian_local_diffeomorph
    {l b ε : ℝ} (H : IsMarkedC1RoundShellApproximation Q g p l b ε e)
    (hl : 0 ≤ l) (hε : ε ≤ 1 / 64) {z : V} (hz : z ∈ openCartesianAnnulus l b) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (e ∘ roundShellCover Q) z := by
  let X := e ∘ roundShellCover Q
  obtain ⟨hsm,_,h₀,_⟩ := H.collar_data hl
  apply DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    (openCartesianAnnulus l b).isOpen hz hsm
  let L : V →L[ℝ] V := mfderiv (𝓡 4) (𝓡 4) X z
  have hi : Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    have he := quadratic_error_le_of_entrywise (g := g) (φ := X) (z := z)
      (by norm_num : (0:ℝ) ≤ 1 / 64) (fun i j => (h₀ z hz i j).le.trans hε) v
    change |g.inner (X z) (L v) (L v) - ‖v‖^2| ≤ _ at he
    rw [hv] at he
    have hzero : g.inner (X z) (0 : V) (0 : V) = 0 := (g.inner (X z) 0).map_zero
    erw [hzero,zero_sub,abs_neg,abs_of_nonneg (sq_nonneg ‖v‖)] at he
    norm_num at he
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg v]
  exact ⟨(L.toLinearMap.linearEquivOfInjective hi rfl).toContinuousLinearEquiv,rfl⟩

theorem bodyChart_cartesian_strain {o : M} {r : ℝ} {φ : OpenPartialHomeomorph V M}
    (h : IsChart g o r φ) {z : V} (hz : z ∈ ball 0 r) :
    ‖pullbackMetricCoefficients g φ z - cartesianFlatMetric‖ ≤ 16 / 1000 := by
  let A := pullbackMetricCoefficients g φ z - cartesianFlatMetric
  let w (i : Fin 4) := EuclideanSpace.single i (1:ℝ)
  have hh (i j : Fin 4) : ‖A (w i) (w j)‖ ≤ 1 / 1000 := by
    have hp : cartesianFlatMetric (w i) (w j) = if i=j then 1 else 0 := by
      change inner ℝ (w i) (w j) = _
      simp [w,EuclideanSpace.inner_single_left]
    change |pullbackMetricCoefficients g φ z (w i) (w j) - cartesianFlatMetric (w i) (w j)| ≤ _
    rw [hp]
    exact h.entrywise_error hz i j
  have H := norm_linearMap_le_of_single_bound A (C := 4*(1 / 1000:ℝ)) (by norm_num)
    (fun i => norm_linearMap_le_of_single_bound _ (by norm_num) (hh i))
  exact H.trans (by norm_num)

/-- The same use of the native Cartesian neck map at one chosen lift works for every
overlapping original harmonic body chart. The true first and second derivatives of its
parameter change are bounded on the overlap, even when the chart radius is small. -/
theorem exists_cartesian_parameters_on_body_chart {ε r : ℝ}
    (H : IsMarkedC1RoundShellApproximation Q g p (1 / 2) 2 ε e) (hε : ε ≤ 1 / 64)
    {o : M} {φ : OpenPartialHomeomorph V M} (hφ : IsChart g o r φ)
    {x z : V} (hx : x ∈ ball 0 r) (hz : z ∈ openCartesianAnnulus (1 / 2) 2)
    (hp : φ x = e (roundShellCover Q z)) :
    ∃ F : V → V, F x = z ∧ ContDiffAt ℝ ∞ F x ∧
      (e ∘ roundShellCover Q) ∘ F =ᶠ[𝓝 x] φ ∧
      (∀ v, ‖fderiv ℝ F x v‖ ≤ 2*‖v‖ ∧ ‖v‖ ≤ 2*‖fderiv ℝ F x v‖) ∧
      Surjective (fderiv ℝ F x) ∧
      ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ 54 * max (64 * ((1 / 1000:ℝ)/r)) (1 / 64) := by
  let X := e ∘ roundShellCover Q
  let U := openCartesianAnnulus (1 / 2) 2
  have hX := (H.collar_data (by norm_num)).1
  have hloc := H.cartesian_local_diffeomorph (by norm_num) hε hz
  let F := hloc.localInverse ∘ φ
  have hFx : F x = z := by
    change hloc.localInverse (φ x) = z
    rw [hp]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hs := hφ.smooth.contMDiffAt (isOpen_ball.mem_nhds hx)
  have hF : ContDiffAt ℝ ∞ F x :=
    contMDiffAt_iff_contDiffAt.mp ((show ContMDiffAt (𝓡 4) (𝓡 4) ∞ hloc.localInverse
      (φ x) by rw [hp]; exact hloc.contMDiffAt_localInverse).comp x hs)
  have heq : X ∘ F =ᶠ[𝓝 x] φ := by
    filter_upwards [hs.continuousAt.preimage_mem_nhds
      (show hloc.localInverse.source ∈ 𝓝 (φ x) by
        rw [hp]; exact hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source)]
      with w hw
    exact hloc.localInverse_right_inv hw
  let A := pullbackMetricCoefficients g φ
  let B := pullbackMetricCoefficients g X
  have hAA := (contDiffOn_pullback_metric_coefficients g isOpen_ball hφ.smooth).contDiffAt
    (isOpen_ball.mem_nhds hx)
  have hm : F x ∈ U := hFx.symm ▸ hz
  have hBB := (contDiffOn_pullback_metric_coefficients g U.isOpen hX).contDiffAt
    (U.isOpen.mem_nhds hm)
  have hg : ∀ᶠ w in 𝓝 x, ∀ v t, A w v t = B (F w) (fderiv ℝ F w v) (fderiv ℝ F w t) := by
    filter_upwards [(hF.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp),
      hF.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds hm),
      heq.eventuallyEq_nhds] with w hw hw' he v t
    exact (pullbackMetricCoefficients_fderiv_of_eventuallyEq g (hw.differentiableAt (by simp))
      ((hX.contMDiffAt (U.isOpen.mem_nhds hw')).mdifferentiableAt (by simp)) he v t).symm
  have ha : ‖A x - cartesianFlatMetric‖ ≤ 1 / 2 :=
    (bodyChart_cartesian_strain hφ hx).trans (by norm_num)
  have hfield := H.cartesian (F x) hm.1.le hm.2.le
  have hb : ‖B (F x) - cartesianFlatMetric‖ ≤ 1 / 2 := hfield.1.le.trans (hε.trans (by norm_num))
  obtain ⟨h1,h2⟩ := derivative_bounds_of_near_flat_pullback _ (le_refl (1 / 2:ℝ)) ha hb
    (fun v => hg.self_of_nhds v v)
  refine ⟨F,hFx,hF,heq,h1,h2,norm_second_derivative_of_bounded_metric_jets hF
    (hAA.differentiableAt (by simp)) (hBB.differentiableAt (by simp)) (fun v t => g.symm _ _ _)
    hg le_rfl ha hb ?_ (hfield.2.le.trans (hε.trans (le_max_right ..)))⟩
  exact (hφ.fderiv_pullbackMetricCoefficients_norm_le hx).trans (by norm_num)

end DifferentialGeometry.FourManifold
