import IndexTheory.Geometry.UnitSphereCovariantExterior

noncomputable section

open Bundle Manifold Module Set Filter DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.MetricUnitTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)
local notation "SFiber" => (Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)

local instance : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)
local instance : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E)
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E)

local instance : NormedAddCommGroup (SFiber →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := SFiber) (F := E)
local instance : NormedSpace ℝ (SFiber →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := SFiber) (F := E)
local instance : NormedAddCommGroup (E →L[ℝ] SFiber →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := SFiber →L[ℝ] E)
local instance : NormedSpace ℝ (E →L[ℝ] SFiber →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := SFiber →L[ℝ] E)

/-- The projection into the fixed ambient chart centered at the basepoint. -/
def projectionChart (g : SmoothRiemannianMetric I M)
    (p : MetricUnitTangent g) (z : SFiber) : E :=
  extChartAt I (base p) (base ((extChartAt SModel p).symm z))

/-- The tautological vector in the fixed ambient tangent trivialization. -/
def tautologicalSectionChart (g : SmoothRiemannianMetric I M)
    (p : MetricUnitTangent g) (z : SFiber) : E :=
  trivToE (I := I) (base p) (base ((extChartAt SModel p).symm z))
    (vec ((extChartAt SModel p).symm z))

omit [T2Space M] in
/-- Both actual sphere-chart coefficient maps are smooth at the chart center. -/
theorem contDiffAt_projectionChart_and_tautologicalSectionChart (g : SmoothRiemannianMetric I M)
    (p : MetricUnitTangent g) :
    ContDiffAt ℝ ∞ (projectionChart g p) (extChartAt SModel p p) ∧
    ContDiffAt ℝ ∞ (tautologicalSectionChart g p) (extChartAt SModel p p) := by
  let q := (extChartAt SModel p).symm
  let z := extChartAt SModel p p
  let a := base p
  let e := trivializationAt E (TangentSpace I) a
  have hq0 : q z = p := (extChartAt SModel p).left_inv (mem_extChartAt_source p)
  have hq : ContMDiffAt SModel SModel ∞ q z :=
    (contMDiffOn_extChartAt_symm (I := SModel) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p))
  have hσ : ContMDiffAt SModel I.tangent ∞ ((inclusion g) ∘ q) z :=
    (inclusion g).contMDiff.contMDiffAt.comp z hq
  have hbase : ContMDiffAt SModel I ∞ (fun y => base (q y)) z :=
    (projection g).contMDiff.contMDiffAt.comp z hq
  have he : base (q z) ∈ e.baseSet := by
    rw [hq0]
    exact mem_baseSet_trivializationAt E (TangentSpace I) a
  constructor
  · exact ((contMDiffAt_extChartAt' (I := I) (by
      rw [hq0]
      exact mem_chart_source H a)).comp z hbase).contDiffAt
  · have hc := ((e.contMDiffAt_iff (IB := I)
      (f := fun y => (⟨base (q y), vec (q y)⟩ : TangentBundle I M))
      (x₀ := z) (e.mem_source.mpr he)).mp hσ).2
    apply hc.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hbase.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with y hy
    exact e.continuousLinearMapAt_apply_of_mem ℝ hy (vec (q y))

/-- The actual tautological derivative agrees locally with its pulled-back
Levi–Civita connection formula. -/
theorem tautologicalCovariantDerivativeChart_eventuallyEq
    (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g) :
    tautologicalCovariantDerivativeChart g p =ᶠ[𝓝 (extChartAt SModel p p)]
      connectionFormDifferential
        (pullbackConnectionForm (leviCivitaConnectionFormInChart g (base p))
          (projectionChart g p)) (tautologicalSectionChart g p) := by
  let q := (extChartAt SModel p).symm
  let z := extChartAt SModel p p
  have hq0 : q z = p := (extChartAt SModel p).left_inv (mem_extChartAt_source p)
  have hq : ContMDiffAt SModel SModel 2 q z :=
    (contMDiffOn_extChartAt_symm (I := SModel) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p))
  have hσ : ContMDiffAt SModel I.tangent 2 ((inclusion g) ∘ q) z :=
    ((inclusion g).contMDiff.of_le (by simp)).contMDiffAt.comp z hq
  have hbase : ContinuousAt (fun y => base (q y)) z :=
    ((projection g).contMDiff.continuous.continuousAt).comp hq.continuousAt
  have hnear := (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by norm_num)).mp hσ
  have hs : (fun y => base (q y)) ⁻¹' (extChartAt I (base p)).source ∈ 𝓝 z :=
    hbase.preimage_mem_nhds ((isOpen_extChartAt_source (I := I) (base p)).mem_nhds
      (by rw [hq0]; exact mem_extChartAt_source (base p)))
  filter_upwards [hnear, hs] with y hy hys
  ext X
  exact leviCivitaDifferentialAlongInChart_apply g (base p)
    (q := fun w => base (q w)) (σ := fun w => vec (q w)) (z := y) hys
    (hy.mdifferentiableAt (by norm_num)) X

/-- Differentiability of the actual tautological covariant derivative coefficients. -/
theorem differentiableAt_tautologicalCovariantDerivativeChart
    (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g) :
    DifferentiableAt ℝ (tautologicalCovariantDerivativeChart g p) (extChartAt SModel p p) := by
  let z := extChartAt SModel p p
  let F := projectionChart g p
  let s := tautologicalSectionChart g p
  let C := leviCivitaConnectionFormInChart g (base p)
  let D := pullbackConnectionForm C F
  obtain ⟨hF, hs⟩ := contDiffAt_projectionChart_and_tautologicalSectionChart g p
  have hFz : F z = extChartAt I (base p) (base p) := by
    change extChartAt I (base p) (base ((extChartAt SModel p).symm (extChartAt SModel p p))) = _
    rw [(extChartAt SModel p).left_inv (mem_extChartAt_source p)]
  have hC : DifferentiableAt ℝ C (F z) := by
    rw [hFz]
    exact leviCivitaConnectionFormInChart_differentiableAt g (base p) (mem_extChartAt_target (base p))
  have hD : DifferentiableAt ℝ D z :=
    (hC.comp z (hF.differentiableAt (by norm_num))).clm_comp
      ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have hflip : DifferentiableAt ℝ (fun y => (D y).flip) z :=
    (ContinuousLinearMap.flipₗᵢ ℝ SFiber E E).toContinuousLinearEquiv.differentiableAt.comp z hD
  have hdiff : DifferentiableAt ℝ (connectionFormDifferential D s) z :=
    ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).add
      (hflip.clm_apply (hs.differentiableAt (by norm_num)))
  exact hdiff.congr_of_eventuallyEq (tautologicalCovariantDerivativeChart_eventuallyEq g p)

end DifferentialGeometry.MetricUnitTangent
