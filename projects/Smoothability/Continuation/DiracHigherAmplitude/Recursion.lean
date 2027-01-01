import Continuation.DiracHigherAmplitude.IntrinsicSmoothness
import Continuation.DiracLocalOperator.NativeSource

/-! Smooth original-spinor radial recursion with the literal local heat sources. -/

noncomputable section

open Bundle MeasureTheory Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

private local instance recursionSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance recursionSpinorRealSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance recursionSpinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance recursionSpinorTower (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance recursionSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance recursionSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance recursionSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance recursionSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- One smooth sequence uses the same leading map, radial domain and original heat operator. -/
theorem exists_smooth_spinor_radial_heat_recursion :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (ρ : ℝ) (U : Set (M × M))
      (χ : M → OpenPartialHomeomorph (M × E4) (M × M)),
      (∀ a, (χ a).source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ)) →
      (∀ a, (χ a).target = U ∩ ((c.cover a : Set M) ×ˢ univ)) →
      (∀ a p, χ a p = (p.1, riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      (∀ a, ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ (χ a) (χ a).source) →
      (∀ a, ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ (χ a).symm (χ a).target) →
      (∀ q ∈ U, IsNormalDomain I M q.1 (Metric.ball 0 (8 * ρ))) →
      ∀ {W : Set (M × M)}, IsOpen W → W ⊆ U →
      (∀ q ∈ W, ∀ r ∈ Icc (0 : ℝ) 1,
        (q.1, riemannianExp I M q.1
          (r • riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)) ∈ W) →
      ∀ A₀ : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
      (∀ x, (x, x) ∈ W → A₀ (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) →
      ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : TotalSpace S s.spinorCore.Fiber × M =>
          (⟨z.2, A₀ (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
            {z | (z.1.proj, z.2) ∈ W} →
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, S))) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : M × TotalSpace S s.spinorCore.Fiber =>
          (⟨z.1, (A₀ (z.1, z.2.proj)).inverse z.2.2⟩ : TotalSpace S s.spinorCore.Fiber))
            {z | (z.1, z.2.proj) ∈ W} →
      ∃ A F : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        A 0 = A₀ ∧
        (∀ n q, A (n + 1) q = spinorRadialTransportIntegral s ρ n A₀ (F n) q) ∧
        (∀ n q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1,
          F n q v = rawBundleConnLap s.metric s.spinConnection (fun y => A n (q.1, y) v) q.2 -
            s.spinCurvatureEndomorphism q.2 (A n q v)) ∧
        (∀ n q, q ∉ W → F n q = 0) ∧
        (∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, A n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
              {z | (z.1.proj, z.2) ∈ W}) ∧
        (∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, F n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
              {z | (z.1.proj, z.2) ∈ W}) ∧
        ∀ n x, (x, x) ∈ W → A (n + 1) (x, x) = ((n + 1 : ℕ) : ℝ)⁻¹ • F n (x, x) := by
  classical
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro ρ U χ hs ht hf hχ hχi hn W hW hWU hstar A₀ hdiag hA hAi
  let C := ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2
  let Smooth (B : C) : Prop :=
    ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, B (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
          {z | (z.1.proj, z.2) ∈ W}
  let T := {B : C // Smooth B}
  have hsource (B : T) := exists_originalLocalHeatSource s hW B.val B.property
  choose source hformula hzero hsmooth using hsource
  let step (n : ℕ) (B : T) : T :=
    ⟨spinorRadialTransportIntegral s ρ n A₀ (source B),
      contMDiffOn_spinorRadialTransportIntegral c ρ U χ hs ht hf hχ hχi hn
        hW hWU hstar n A₀ (source B) hA hAi (hsmooth B)⟩
  let seq : ℕ → T := Nat.rec ⟨A₀, hA⟩ step
  refine ⟨fun n => (seq n).val, fun n => source (seq n), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n q
    rfl
  · intro n q hq v
    exact hformula (seq n) q hq v
  · intro n q hq
    exact hzero (seq n) q hq
  · intro n
    exact (seq n).property
  · intro n
    exact hsmooth (seq n)
  · intro n x hx
    exact spinorRadialTransportIntegral_diag s ρ n A₀ (source (seq n)) x (hdiag x hx)
      (hn (x, x) (hWU hx))

end Smoothability.SpinSpinCCompatibility
