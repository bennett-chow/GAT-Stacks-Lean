import Continuation.SignatureMetricJets.NativeRegularity

/-! Regularity of the original chart-defined covariant derivative at actual interior points. -/
noncomputable section
open Bundle Filter Set Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem contMDiffAt_covDerivAlong_of_isInteriorPoint
    (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} {Z : ∀ t, TangentSpace I (γ t)} {t₀ : ℝ} {m : ℕ∞} {n : ℕ∞ω}
    (hZ : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent n
      (fun t => (⟨γ t, Z t⟩ : TangentBundle I M)) t₀)
    (hmn : (m : ℕ∞ω) + 1 ≤ n) (hint : I.IsInteriorPoint (γ t₀)) :
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent m
      (fun t => (⟨γ t, covDerivAlong g γ Z t⟩ : TangentBundle I M)) t₀ := by
  have hone : (1 : ℕ∞ω) ≤ n := (le_add_of_nonneg_left zero_le).trans hmn
  have hγ := (Bundle.contMDiffAt_totalSpace.mp hZ).1
  have h := (LeviCivita g).contMDiffAt_derivAlongWithin_univ inferInstance (hZ.of_le hmn)
  have hnear := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hγ.of_le hone)
  have hinterior : ∀ᶠ t in 𝓝 t₀, I.IsInteriorPoint (γ t) :=
    hγ.continuousAt ((I.isOpen_interior (n := ∞) (by simp)).mem_nhds hint)
  apply h.congr_of_eventuallyEq
  filter_upwards [hnear, hinterior] with t ht hit
  exact congrArg (fun v => (⟨γ t, v⟩ : TangentBundle I M))
    (covDerivAlong_eq_native g γ Z t (I.isInteriorPoint_iff.mp hit)
      (ht.mdifferentiableAt (by simp)))

theorem contMDiff_covDerivAlong [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} {Z : ∀ t, TangentSpace I (γ t)} {m : ℕ∞} {n : ℕ∞ω}
    (hZ : ContMDiff 𝓘(ℝ, ℝ) I.tangent n
      (fun t => (⟨γ t, Z t⟩ : TangentBundle I M)))
    (hmn : (m : ℕ∞ω) + 1 ≤ n) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent m
      (fun t => (⟨γ t, covDerivAlong g γ Z t⟩ : TangentBundle I M)) := by
  intro t
  exact contMDiffAt_covDerivAlong_of_isInteriorPoint g hZ.contMDiffAt hmn
    BoundarylessManifold.isInteriorPoint

end DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
