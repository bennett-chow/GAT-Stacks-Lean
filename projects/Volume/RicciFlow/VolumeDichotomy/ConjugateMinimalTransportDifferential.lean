/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MinimalConjugateRows
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
import DifferentialGeometry.Geometry.Operator.Scaling
import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
import DifferentialGeometry.Geometry.Curvature.ScalarPullback

/-! # Exact differential naturality for conjugate pole transport -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M]

def conjugateAffinePullbackMetric
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : ℝ) (ha : 0 < a) (h : ℝ)
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (s : ℝ) : SmoothRiemannianMetric 𝓘(ℝ, E) M :=
  Diffeomorph.pullbackMetric (scaleMetric a ha (G ((s - h) / a))) Φ

def conjugateAffinePullbackDensity (k : ℝ → M → ℝ) (a h : ℝ)
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (s : ℝ) (x : M) : ℝ :=
  (a ^ 2)⁻¹*k ((s - h) / a) (Φ x)

omit [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
/-- This is the actual backward conjugate equation under the affine time
change, spatial pullback and dimension-four density normalization. -/
theorem IsConjugateFundamentalDensity.affine_pullback_backward
    (hdim : Module.finrank ℝ E = 4)
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l : ℝ} {p : M} {k : ℝ → M → ℝ}
    (H : IsConjugateFundamentalDensity G l 0 p k) {a : ℝ} (ha : 0 < a) (h : ℝ)
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) {s : ℝ} (hs : (s - h) / a ∈ Ioo l 0) (x : M) :
    let A := conjugateAffinePullbackMetric G a ha h Φ
    let K := conjugateAffinePullbackDensity k a h Φ
    HasDerivAt (fun t => K t x)
      (-laplacian (LeviCivita (A s)) (A s) (K s) x+metricScalarAt (A s) x*K s x) s := by
  intro A K
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let τ := (s - h) / a
  let q := G τ
  let ρ := k τ
  let factor := (a ^ 2)⁻¹
  have hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ := by
    apply contMDiffOn_univ.mp
    exact H.smooth.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun y _ => ⟨hs,mem_univ y⟩)
  have hLambdaρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (factor • ρ) := contMDiff_const.mul hρ
  have hg := (gradientFun_contMDiffAt q (hρ.contMDiffAt (x := Φ x))).mdifferentiableAt
    (by simp)
  have hgLambda := (gradientFun_contMDiffAt q (hLambdaρ.contMDiffAt (x := Φ x))).mdifferentiableAt
    (by simp)
  have hl := laplacian_pullbackCross (scaleMetric a ha q) Φ
    ((hLambdaρ.contMDiffAt (x := Φ x)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
  rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric] at hl
  have hconn : LeviCivita (scaleMetric a ha q) = LeviCivita q := lcConn_scaleMetric a ha q
  rw [hconn,laplacian_scaleMetric a ha (LeviCivita q) q hgLambda,
    laplacian_smul_at (LeviCivita q) q factor
      (Eventually.of_forall (hρ.mdifferentiable (by simp))) hg] at hl
  have hscalar := metricScalarAt_pullback_scaleMetricCross q Φ a ha x
  rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric] at hscalar
  have hd := (((H.backward τ hs (Φ x)).comp s
    (((hasDerivAt_id s).sub_const h).div_const a)).const_mul factor)
  convert hd using 1
  · rfl
  · change -laplacian (LeviCivita (Diffeomorph.pullbackMetric (scaleMetric a ha q) Φ))
      (Diffeomorph.pullbackMetric (scaleMetric a ha q) Φ) ((factor • ρ) ∘ Φ) x+
        metricScalarAt (Diffeomorph.pullbackMetric (scaleMetric a ha q) Φ) x*(factor*ρ (Φ x)) = _
    rw [hl,hscalar]
    dsimp only [q,ρ,τ]
    ring

end RicciFlow.VolumeDichotomy
