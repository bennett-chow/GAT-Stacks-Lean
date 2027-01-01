import Continuation.SignatureJacobiEquation.SurfaceCommutator
import Continuation.SignatureRadialMetric.MetricDerivative
import Continuation.DiracPontryagin.LeviCivitaCurvature

/-! The surface curvature identity for the original metric covariant derivative. -/
noncomputable section
open Bundle Filter Set Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem original_native (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    (W : ∀ t, TangentSpace I (γ t)) {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    covDerivAlong g γ W t = (LeviCivita g).derivAlongWithin γ W univ t :=
  covDerivAlong_eq_native g γ W t
    (by rw [(isOpen_extChartAt_target (γ t)).interior_eq]
        exact mem_extChartAt_target (γ t)) hγ

private theorem iterated_original_native (g : SmoothRiemannianMetric I M)
    {f : ℝ × ℝ → M} (Z : ∀ q, TangentSpace I (f q)) {p : ℝ × ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 f p) :
    covDerivAlong g (fun s => f (s, p.2))
        (fun s => covDerivAlong g (fun t => f (s, t)) (fun t => Z (s, t)) p.2) p.1 =
      (LeviCivita g).derivAlongWithin (fun s => f (s, p.2))
        (fun s => (LeviCivita g).derivAlongWithin (fun t => f (s, t))
          (fun t => Z (s, t)) univ p.2) univ p.1 := by
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 (fun s : ℝ => (s, p.2)) :=
    contMDiff_iff_contDiff.mpr (by fun_prop)
  have hnear := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp hf
  have heq : ∀ᶠ s in 𝓝 p.1,
      covDerivAlong g (fun t => f (s, t)) (fun t => Z (s, t)) p.2 =
        (LeviCivita g).derivAlongWithin (fun t => f (s, t)) (fun t => Z (s, t)) univ p.2 := by
    filter_upwards [hc.continuous.continuousAt.tendsto.eventually hnear] with s hs
    exact original_native g _ ((hs.comp p.2
      (contMDiffAt_iff_contDiffAt.mpr (by fun_prop))).mdifferentiableAt (by simp))
  rw [Variation.covDerivAlong_congr_of_eventuallyEq g (fun s => f (s, p.2)) heq]
  exact original_native g _ ((hf.comp p.1 hc.contMDiffAt).mdifferentiableAt (by simp))

/-- The original chart derivative has the intrinsic surface curvature commutator. -/
theorem covDerivAlong_surface_commutator [T2Space M]
    (g : SmoothRiemannianMetric I M) {f : ℝ × ℝ → M}
    {Z : ∀ q, TangentSpace I (f q)} {p : ℝ × ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f p)
    (hZ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
      (fun q => (⟨f q, Z q⟩ : TangentBundle I M)) p) :
    covDerivAlong g (fun s => f (s, p.2))
        (fun s => covDerivAlong g (fun t => f (s, t)) (fun t => Z (s, t)) p.2) p.1 -
      covDerivAlong g (fun t => f (p.1, t))
        (fun t => covDerivAlong g (fun s => f (s, t)) (fun s => Z (s, t)) p.1) p.2 =
      riemannOp (LeviCivita g) (f p)
        (mfderiv 𝓘(ℝ, ℝ) I (fun s => f (s, p.2)) p.1 (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun t => f (p.1, t)) p.2 (1 : ℝ)) (Z p) := by
  have hswap : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1
      (fun q : ℝ × ℝ => f (q.2, q.1)) (p.2, p.1) :=
    (hf.of_le (by simp)).comp (p.2, p.1)
      (contMDiffAt_iff_contDiffAt.mpr (by fun_prop))
  rw [iterated_original_native g Z (hf.of_le (by simp)),
    iterated_original_native g (fun q : ℝ × ℝ => Z (q.2, q.1)) hswap]
  exact (LeviCivita g).derivAlongWithin_surface_commutator hf hZ

end DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
