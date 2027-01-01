import Continuation.SignatureNormalChart.LocalInverse

/-! Original chosen exponential chart and its inverse. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

def expMapDiffeo (g : SmoothRiemannianMetric I M) (p : M) :
    PartialDiffeomorph 𝓘(ℝ, E) I E M 1 :=
  Classical.choose (exists_exp_pd_chart (I := I) g p)

lemma zero_mem_expMapDiffeo_source (g : SmoothRiemannianMetric I M) (p : M) :
    (0 : E) ∈ (expMapDiffeo (I := I) g p).source :=
  (Classical.choose_spec (exists_exp_pd_chart (I := I) g p)).1

lemma expMapDiffeo_apply_eq (g : SmoothRiemannianMetric I M) (p : M)
    {v : E} (hv : v ∈ (expMapDiffeo (I := I) g p).source) :
    expMapDiffeo (I := I) g p v =
      (expMap (I := I) g p (show TangentSpace I p from v) : M) :=
  (Classical.choose_spec (exists_exp_pd_chart (I := I) g p)).2.1 v hv

lemma exp_target_sub_chart (g : SmoothRiemannianMetric I M) (p : M) :
    (expMapDiffeo (I := I) g p).target ⊆ (chartAt H p).source :=
  (Classical.choose_spec (exists_exp_pd_chart (I := I) g p)).2.2

lemma expMapDiffeo_zero (g : SmoothRiemannianMetric I M) (p : M) :
    expMapDiffeo (I := I) g p (0 : E) = p := by
  classical
  rw [expMapDiffeo_apply_eq (I := I) g p (zero_mem_expMapDiffeo_source (I := I) g p)]
  exact expMap_zero (I := I) g p

lemma p_mem_expMapDiffeo_target (g : SmoothRiemannianMetric I M) (p : M) :
    p ∈ (expMapDiffeo (I := I) g p).target := by
  classical
  have h := (expMapDiffeo (I := I) g p).map_source
    (zero_mem_expMapDiffeo_source (I := I) g p)
  rw [expMapDiffeo_zero] at h
  exact h

def normalChartAt (g : SmoothRiemannianMetric I M) (p : M) :
    PartialDiffeomorph I 𝓘(ℝ, E) M E 1 :=
  (expMapDiffeo (I := I) g p).symm

@[simp] lemma normalChartAt_source_eq (g : SmoothRiemannianMetric I M) (p : M) :
    (normalChartAt (I := I) g p).source = (expMapDiffeo (I := I) g p).target := rfl

@[simp] lemma normalChartAt_target_eq (g : SmoothRiemannianMetric I M) (p : M) :
    (normalChartAt (I := I) g p).target = (expMapDiffeo (I := I) g p).source := rfl

@[simp] lemma normalChartAt_toPartialEquiv (g : SmoothRiemannianMetric I M) (p : M) :
    (normalChartAt (I := I) g p).toPartialEquiv =
      (expMapDiffeo (I := I) g p).toPartialEquiv.symm := rfl

lemma normalChartAt_open_source (g : SmoothRiemannianMetric I M) (p : M) :
    IsOpen (normalChartAt (I := I) g p).source :=
  (normalChartAt (I := I) g p).open_source

lemma normalChartAt_open_target (g : SmoothRiemannianMetric I M) (p : M) :
    IsOpen (normalChartAt (I := I) g p).target :=
  (normalChartAt (I := I) g p).open_target

theorem normalChartAt_source (g : SmoothRiemannianMetric I M) (p : M) :
    p ∈ (normalChartAt (I := I) g p).source := by
  rw [normalChartAt_source_eq]
  exact p_mem_expMapDiffeo_target (I := I) g p

theorem normalChartAt_centre (g : SmoothRiemannianMetric I M) (p : M) :
    normalChartAt (I := I) g p p = (0 : E) := by
  classical
  have h_inv : (expMapDiffeo (I := I) g p).symm
      ((expMapDiffeo (I := I) g p) (0 : E)) = (0 : E) :=
    (expMapDiffeo (I := I) g p).left_inv (zero_mem_expMapDiffeo_source (I := I) g p)
  rw [expMapDiffeo_zero] at h_inv
  exact h_inv

lemma zero_mem_normalChartAt_target (g : SmoothRiemannianMetric I M) (p : M) :
    (0 : E) ∈ (normalChartAt (I := I) g p).target := by
  rw [normalChartAt_target_eq]
  exact zero_mem_expMapDiffeo_source (I := I) g p

lemma normalChartAt_symm_zero (g : SmoothRiemannianMetric I M) (p : M) :
    (normalChartAt (I := I) g p).symm (0 : E) = p := by
  classical
  have : (normalChartAt (I := I) g p).symm (0 : E) =
      (expMapDiffeo (I := I) g p) (0 : E) := rfl
  rw [this]
  exact expMapDiffeo_zero (I := I) g p

lemma normalChartAt_left_inv (g : SmoothRiemannianMetric I M) (p : M)
    {q : M} (hq : q ∈ (normalChartAt (I := I) g p).source) :
    (normalChartAt (I := I) g p).symm (normalChartAt (I := I) g p q) = q :=
  (normalChartAt (I := I) g p).left_inv hq

lemma normalChartAt_right_inv (g : SmoothRiemannianMetric I M) (p : M)
    {y : E} (hy : y ∈ (normalChartAt (I := I) g p).target) :
    normalChartAt (I := I) g p ((normalChartAt (I := I) g p).symm y) = y :=
  (normalChartAt (I := I) g p).right_inv hy

lemma normalChartAt_symm_apply (g : SmoothRiemannianMetric I M) (p : M)
    {v : E} (hv : v ∈ (normalChartAt (I := I) g p).symm.source) :
    (normalChartAt (I := I) g p).symm v =
      (expMap (I := I) g p (show TangentSpace I p from v) : M) := by
  classical
  have hv' : v ∈ (expMapDiffeo (I := I) g p).source := by
    have : (normalChartAt (I := I) g p).symm.source =
        (normalChartAt (I := I) g p).target := rfl
    rw [this] at hv
    rw [normalChartAt_target_eq] at hv
    exact hv
  have h_fun : (normalChartAt (I := I) g p).symm v =
      (expMapDiffeo (I := I) g p) v := rfl
  rw [h_fun]
  exact expMapDiffeo_apply_eq (I := I) g p hv'

lemma normalChartAt_contMDiffOn (g : SmoothRiemannianMetric I M) (p : M) :
    ContMDiffOn I 𝓘(ℝ, E) 1 (normalChartAt (I := I) g p)
      (normalChartAt (I := I) g p).source :=
  (normalChartAt (I := I) g p).contMDiffOn_toFun

lemma normalChartAt_symm_contMDiffOn (g : SmoothRiemannianMetric I M) (p : M) :
    ContMDiffOn 𝓘(ℝ, E) I 1 (normalChartAt (I := I) g p).symm
      (normalChartAt (I := I) g p).target :=
  (normalChartAt (I := I) g p).contMDiffOn_invFun

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
