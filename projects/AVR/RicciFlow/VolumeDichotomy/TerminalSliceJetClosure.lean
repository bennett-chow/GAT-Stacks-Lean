/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CompactCurvatureBounds
import RicciFlow.VolumeDichotomy.ScalarSpatialDifferential
import RicciFlow.VolumeDichotomy.TangentGoodSlice

/-! Positive curvature jets at a terminal regular slice follow from their
vanishing on earlier regular slices. The input is the native joint smoothness
of the actual Ricci flow metrics, including the terminal endpoint. No
terminal jet continuity or terminal jet vanishing is assumed. -/
noncomputable section
open Set Filter Bundle Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u

section MetricFamily
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Actual spatial curvature norms are continuous up to either endpoint of
a closed slab of a native smooth Ricci flow. -/
theorem native_curvDerivNorm_continuousOn_closed_slab
    {g : ℝ → SmoothRiemannianMetric I M} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ T) (j : ℕ) (x : M) :
    ContinuousOn (fun t => curvDerivNorm j (g t) x) (Icc a b) := by
  have hjoint := curvDerivNormSq_joint_continuousOn_of_joint_metric g
    ((hg.locallySmooth a (hsub (left_mem_Icc.mpr hab.le))
      b (hsub (right_mem_Icc.mpr hab.le)) hab.le).contMDiffOn) j
  exact (hjoint.comp
    ((continuous_id : Continuous (fun t : ℝ => t)).prodMk continuous_const).continuousOn
    (fun t ht => ⟨ht,mem_univ x⟩)).sqrt

/-- Vanishing on the half-open slab forces vanishing at its terminal time;
continuity is derived from the actual native metric family. -/
theorem native_curvDerivNorm_eq_zero_at_terminal
    {g : ℝ → SmoothRiemannianMetric I M} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ T) (j : ℕ)
    (hzero : ∀ t ∈ Ico a b, ∀ x, curvDerivNorm j (g t) x = 0) :
    ∀ x, curvDerivNorm j (g b) x = 0 := by
  intro x
  have heq : EqOn (fun t => curvDerivNorm j (g t) x) (fun _ => 0) (Ico a b) :=
    fun t ht => hzero t ht x
  exact heq.of_subset_closure
    (native_curvDerivNorm_continuousOn_closed_slab hg hab hsub j x) continuousOn_const
    Ico_subset_Icc_self (by rw [closure_Ico hab.ne]) (right_mem_Icc.mpr hab.le)
end MetricFamily

/-- Actual vanishing of a curvature norm is vanishing of the genuine
covariant curvature tensor at the point. -/
theorem curvCovDeriv_apply_eq_zero_of_curvDerivNorm_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (j : ℕ) (x : M)
    (hzero : curvDerivNorm j g x = 0) : curvCovDeriv g j x = 0 := by
  apply (normSq0S_eq_zero_iff g x (j+4) _).mp
  have hnonneg := normSq0S_nonneg g x (j+4) (curvCovDeriv g j x)
  exact le_antisymm (Real.sqrt_eq_zero'.mp hzero) hnonneg

-- Thin versions of the pinned ConvergenceChartRegularClauses and
-- RegularPartIntrinsicBall adapters, whose modules are outside the package facade.
private theorem regularChart_curvDerivNorm_sliceMetric
    {I : Set ℝ} {F : MetricFlow.{u} I} (φ : F.RegularChart) {t : ℝ}
    (ht : t ∈ φ.openTimes) {n : ℕ} (hn : φ.dim = n) (j : ℕ) (x : φ.Carrier) :
    curvDerivNorm j (φ.metric t) x =
      curvDerivNorm j (SliceManifold.metric F t n) (φ.toSliceManifold ht hn x) := by
  subst hn
  rw [← curvDerivNorm_localPullMetric (SliceManifold.metric F t φ.dim)
    (φ.toSliceManifold ht rfl) (φ.isLocalDiffeomorph_toSliceManifold ht rfl) j x,
    φ.localPullMetric_sliceMetric]

private theorem regularChart_eventually_Icc_subset_openTimes
    {I : Set ℝ} {F : MetricFlow.{u} I} (φ : F.RegularChart) (hI : I.OrdConnected)
    {t : ℝ} (htI : t ∈ I) (ht : t ∈ φ.openTimes) :
    ∀ᶠ s in 𝓝[<] t, s ∈ I → Icc s t ⊆ φ.openTimes := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.1 (φ.openTimes_mem_nhdsWithin t ht)
  filter_upwards [Ioo_mem_nhdsLT (show t-ε<t by linarith)] with s hs hsI r hr
  refine hsub ⟨?_,hI.out hsI htI hr⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_sub_lt_iff]
  constructor <;> linarith [hr.1,hr.2,hs.1]

/-- Every positive curvature norm on the canonical terminal slice is zero
when it is zero on every earlier canonical slice. The actual chart maps
supply both transfers; no all-regular witness or comparison chart is needed. -/
theorem sliceMetric_curvature_norms_eq_zero_at_terminal
    {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {b : ℝ} (hb : b ∈ I) (hleft : ∃ a ∈ I, a < b) (n : ℕ)
    (hzero : ∀ t ∈ I, t < b → ∀ j : ℕ, ∀ x : SliceManifold F t n,
      curvDerivNorm (j+1) (SliceManifold.metric F t n) x = 0) :
    ∀ j : ℕ, ∀ x : SliceManifold F b n,
      curvDerivNorm (j+1) (SliceManifold.metric F b n) x = 0 := by
  let : SigmaCompactSpace (SliceManifold F b n) := SliceManifold.sigmaCompactSpace hI hIn
  intro j x
  obtain ⟨φ,⟨ht,hn⟩,z,rfl⟩ := x.exists_eq_toSliceManifold
  obtain ⟨a₀,ha₀,ha₀b⟩ := hleft
  have hnear : ∀ᶠ a in 𝓝[<] b, a ∈ Ioo a₀ b := Ioo_mem_nhdsLT ha₀b
  obtain ⟨a,ha,hwin⟩ := (hnear.and
    (regularChart_eventually_Icc_subset_openTimes φ hI hb ht)).exists
  have haI : a ∈ I := hI.out ha₀ hb ⟨ha.1.le,ha.2.le⟩
  have hwindow : Icc a b ⊆ φ.openTimes := hwin haI
  have hz := native_curvDerivNorm_eq_zero_at_terminal φ.isRicciFlowOn ha.2
    (hwindow.trans φ.openTimes_subset) (j+1) (fun t ht' z' => by
      have htO := hwindow (Ico_subset_Icc_self ht')
      rw [regularChart_curvDerivNorm_sliceMetric φ htO hn]
      exact hzero t (φ.times_subset (φ.openTimes_subset htO)) ht'.2 j _) z
  rw [regularChart_curvDerivNorm_sliceMetric φ ht hn] at hz
  exact hz

/-- Tensor-valued terminal closure of every positive curvature derivative. -/
theorem sliceMetric_curvature_jets_eq_zero_at_terminal
    {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {b : ℝ} (hb : b ∈ I) (hleft : ∃ a ∈ I, a < b) (n : ℕ)
    (hzero : ∀ t ∈ I, t < b → ∀ j : ℕ, ∀ x : SliceManifold F t n,
      curvDerivNorm (j+1) (SliceManifold.metric F t n) x = 0) :
    ∀ j : ℕ, ∀ x : SliceManifold F b n,
      curvCovDeriv (SliceManifold.metric F b n) (j+1) x = 0 := by
  intro j x
  exact curvCovDeriv_apply_eq_zero_of_curvDerivNorm_eq_zero _ _ _
    (sliceMetric_curvature_norms_eq_zero_at_terminal F hI hIn hb hleft n hzero j x)

section ScalarConstant
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [ConnectedSpace M]

/-- First curvature-jet vanishing implies spatial scalar constancy on a
connected actual Riemannian manifold. No curvature sign is required. -/
theorem metricScalar_constant_of_curvDerivNorm_one_eq_zero
    (g : SmoothRiemannianMetric I M) (hzero : ∀ x, curvDerivNorm 1 g x = 0) :
    ∃ S : ℝ, ∀ x, metricScalarAt g x = S := by
  apply metricScalar_const_of_dScalar_zero g
  intro x v
  have h := scalar_gradient_inner_le_nablaRm g x v
  have hnorm : Real.sqrt (normSq0S g x 5 (iterCov g 4 (metricRm04 g) 1 x)) =
      curvDerivNorm 1 g x := by
    rw [curvDerivNorm,curvDerivNormSq,curvCovDeriv_normSq_eq]
  rw [inner_gradientFun,hnorm,hzero x,mul_zero,zero_mul] at h
  rw [differential1FormFun_apply_eq_mvfderiv]
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

/-- At a captured scalar-one center, the spatially constant scalar is one. -/
theorem metricScalar_eq_one_of_curvDerivNorm_one_eq_zero
    (g : SmoothRiemannianMetric I M) (hzero : ∀ x, curvDerivNorm 1 g x = 0)
    (x₀ : M) (hanchor : metricScalarAt g x₀ = 1) :
    ∀ x, metricScalarAt g x = 1 := by
  obtain ⟨S,hS⟩ := metricScalar_constant_of_curvDerivNorm_one_eq_zero g hzero
  intro x
  exact (hS x).trans ((hS x₀).symm.trans hanchor)
end ScalarConstant

/-- A connected native terminal slice with a scalar-one captured center
has scalar identically one, from earlier positive curvature-jet vanishing. -/
theorem sliceMetric_scalar_eq_one_at_terminal
    {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {b : ℝ} (hb : b ∈ I) (hleft : ∃ a ∈ I, a < b) (n : ℕ)
    [ConnectedSpace (SliceManifold F b n)]
    (hzero : ∀ t ∈ I, t < b → ∀ j : ℕ, ∀ x : SliceManifold F t n,
      curvDerivNorm (j+1) (SliceManifold.metric F t n) x = 0)
    (x₀ : SliceManifold F b n) (hanchor : metricScalarAt (SliceManifold.metric F b n) x₀ = 1) :
    ∀ x, metricScalarAt (SliceManifold.metric F b n) x = 1 := by
  exact metricScalar_eq_one_of_curvDerivNorm_one_eq_zero _
    (sliceMetric_curvature_norms_eq_zero_at_terminal F hI hIn hb hleft n hzero 0) x₀ hanchor

end RicciFlow.VolumeDichotomy
