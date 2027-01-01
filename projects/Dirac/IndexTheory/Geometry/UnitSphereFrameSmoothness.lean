import IndexTheory.Geometry.UnitSphereFiberFrame
import DifferentialGeometry.Bundle.Section

noncomputable section
open Bundle Manifold DifferentialGeometry Module
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.MetricUnitTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace P] [ChartedSpace HP P] {n : ℕ}

local notation "SModel" => 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)

/-- Smooth orthonormal frames give smooth sphere-fiber parametrizations even
when the basepoint varies through an arbitrary smooth map. -/
theorem contMDiff_fiberParametrizationOfBasis_along
    (g : SmoothRiemannianMetric I M) (q : ContMDiffMap IP I P M ∞)
    (b : (y : P) → Basis (Fin (n+1)) ℝ (TangentSpace I (q y)))
    (hb : ∀ y i j, g.inner (q y) (b y i) (b y j) = if i = j then 1 else 0)
    (hs : ∀ i, ContMDiff IP I.tangent ∞ (fun y => (⟨q y,b y i⟩ : TangentBundle I M))) :
    ContMDiff (IP.prod (𝓡 n)) SModel ∞
      (fun z : P × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 =>
        fiberParametrizationOfBasis g (q z.1) (b z.1) (hb z.1) z.2) := by
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩
  apply (contMDiff_iff g _).mpr
  have hq : ContMDiff (IP.prod (𝓡 n)) I ∞
      (fun z : P × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 => q z.1) :=
    q.contMDiff.comp contMDiff_fst
  have hh := hq.sum_bundle Finset.univ (fun i _ =>
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp
      (contMDiff_coe_sphere.comp contMDiff_snd)).smul_bundle
        ((hs i).comp contMDiff_fst)))
  apply hh.congr
  intro z
  change (fiberParametrizationOfBasis g (q z.1) (b z.1) (hb z.1) z.2).val =
    (⟨q z.1, ∑ i, z.2.val i • b z.1 i⟩ : TangentBundle I M)
  have h := vec_fiberParametrizationOfBasis g (q z.1) (b z.1) (hb z.1) z.2
  exact (congrArg (fun v => (⟨q z.1,v⟩ : TangentBundle I M)) h)

end DifferentialGeometry.MetricUnitTangent
