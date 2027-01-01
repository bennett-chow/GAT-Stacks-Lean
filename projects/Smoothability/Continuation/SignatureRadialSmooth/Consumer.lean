import Continuation.SignatureRadialSmooth.All
/-! Uniform smoothness, actual center derivatives, infinite families and dimension zero. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Connection
open Exponential Variation CovariantDerivativeAlong
open scoped Manifold ContDiff Topology
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

example (g : SmoothRiemannianMetric I M) (p : M) (η X : TangentSpace I p) :
    radialTransportSection g p η p = η ∧
      LeviCivita g (radialTransportSection g p η) p X = 0 :=
  ⟨radialTransportSection_center g p η, radialTransportSection_leviCivita_center g p η X⟩

example (g : SmoothRiemannianMetric I M) (p : M) (v : ℕ → TangentSpace I p) :
    ∃ W : ℕ → ContMDiffSection I E ∞ (TangentSpace I : M → Type _),
      (∀ n, W n p = v n) ∧ ∀ n (X : TangentSpace I p), LeviCivita g (W n) p X = 0 := by
  obtain ⟨χ, W, -, -, hg⟩ := exists_localized_radial_transport_sections g p v
  have heq (n : ℕ) : (fun y => W n y) =ᶠ[𝓝 p] radialTransportSection g p (v n) :=
    hg.mono fun y hy => hy n
  refine ⟨W, fun n => (heq n).eq_of_nhds.trans (radialTransportSection_center g p (v n)), ?_⟩
  intro n X
  have h := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((W n).contMDiff.mdifferentiableAt (by simp))
    ((radialTransportSection_contMDiffAt_center g p (v n)).mdifferentiableAt (by simp))
    (by simp) (heq n)
  exact (congrArg (fun L => L X) h).trans (radialTransportSection_leviCivita_center g p (v n) X)

example (g : SmoothRiemannianMetric I M) (p : M) (X η : TangentSpace I p)
    (hX : @norm E _ X < radialRadius g p) :
    covDerivAlong g (fun s : ℝ => expMap g p (s • X))
      (fun s : ℝ => radialTransportSection g p η (expMap g p (s • X))) (-(1 / 2 : ℝ)) = 0 :=
  radialTransportSection_covDerivAlong_center_zero g p hX η _ ⟨by norm_num, by norm_num⟩
end

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ))
    (p : Fin 0 → ℝ) (η X : TangentSpace 𝓘(ℝ, Fin 0 → ℝ) p) :
    ContMDiffAt 𝓘(ℝ, Fin 0 → ℝ) (𝓘(ℝ, Fin 0 → ℝ)).tangent ∞
        (T% (radialTransportSection g p η)) p ∧
      LeviCivita g (radialTransportSection g p η) p X = 0 :=
  ⟨radialTransportSection_contMDiffAt_center g p η,
    radialTransportSection_leviCivita_center g p η X⟩
