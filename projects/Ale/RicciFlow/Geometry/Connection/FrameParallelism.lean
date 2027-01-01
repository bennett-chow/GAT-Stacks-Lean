/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.ParallelFrame
import RicciFlow.Geometry.Connection.FrameCoordinates
import DifferentialGeometry.Geometry.Connection.Trivial

/-! # Constructing an actual parallelism from a smooth orthonormal frame

The connection is the trivial connection transported through the actual
metric coefficient map. Its derivative formula is retained explicitly; the
construction assumes neither parallelness nor a preexisting flat connection.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A smooth full orthonormal frame constructs an actual smooth connection
making exactly that frame parallel, for exactly the given metric. The
connection differentiates the actual metric frame coefficients. -/
theorem exists_parallelism_of_orthonormal_frame
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0) :
    ∃ P : SmoothOrthonormalParallelism I M ι,
      P.metric = g ∧ P.frame = X ∧
      CovariantDerivative.ContMDiffCovariantDerivative P.connection ∞ ∧
      ∀ Y x v, P.connection Y x v =
        (metricFrameCoordinates g X hframe horth x).symm
          (mvfderiv I (fun y => metricFrameCoordinates g X hframe horth y (Y y)) x v) := by
  let q := metricFrameCoordinates g X hframe horth
  have hq : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] EuclideanSpace ℝ ι)) ∞
      (fun x => (⟨x, (q x).toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] EuclideanSpace ℝ ι)
          (fun x => TangentSpace I x →L[ℝ] Bundle.Trivial M (EuclideanSpace ℝ ι) x))) := by
    apply contMDiff_continuousLinearMap_section_of_apply
    intro Y x
    exact (contMDiffAt_section (F := EuclideanSpace ℝ ι)
      (E := Bundle.Trivial M (EuclideanSpace ℝ ι)) x).mpr
        ((contMDiff_metricFrameCoordinates_apply g X hframe horth Y) x)
  have hqi : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ ι →L[ℝ] E)) ∞
      (fun x => (⟨x, (q x).symm.toContinuousLinearMap⟩ :
        TotalSpace (EuclideanSpace ℝ ι →L[ℝ] E)
          (fun x => Bundle.Trivial M (EuclideanSpace ℝ ι) x →L[ℝ] TangentSpace I x))) := by
    simpa only [ContinuousLinearMap.inverse_equiv] using
      hq.clm_bundle_inverse (fun _ => ContinuousLinearMap.isInvertible_equiv)
  let D := CovariantDerivative.pullbackFiberwiseLinearEquiv
    (fun x => (q x).toLinearEquiv) (hq.clm_bundle_map.of_le (by simp))
      (CovariantDerivative.trivial I M (EuclideanSpace ℝ ι))
  have hD : CovariantDerivative.ContMDiffCovariantDerivative D ∞ :=
    CovariantDerivative.ContMDiffCovariantDerivative.pullbackFiberwiseLinearEquiv
      (fun x => (q x).toLinearEquiv) hq.clm_bundle_map hqi.clm_bundle_map _
  have hparallel (i : ι) (x : M) : D (X i) x = 0 := by
    have hc : (fun y => q y (X i y)) = fun _ => EuclideanSpace.single i 1 := by
      funext y
      ext j
      change g.inner y (X i y) (X j y) = _
      rw [horth]
      simp [eq_comm]
    ext v
    change (q x).symm (mvfderiv I (fun y => q y (X i y)) x v) = 0
    rw [hc, mvfderiv_const]
    simp
  refine ⟨⟨g, D, X, hframe, horth, hparallel⟩, rfl, rfl, hD, ?_⟩
  intro Y x v
  rfl

/-- A smooth fiberwise linear frame which is orthonormal for the actual metric
constructs a smooth parallelism. The frame property follows from its pointwise
linear equivalences and the given orthonormal basis. -/
theorem exists_parallelism_of_linear_frame
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (b : OrthonormalBasis ι ℝ W) (g : SmoothRiemannianMetric I M)
    (e : ∀ x : M, W ≃L[ℝ] TangentSpace I x)
    (he : ∀ w, ContMDiff I I.tangent ∞ (fun x => (⟨x, e x w⟩ : TangentBundle I M)))
    (ho : ∀ x v w, g.inner x (e x v) (e x w) = inner ℝ v w) :
    ∃ P : SmoothOrthonormalParallelism I M ι,
      P.metric = g ∧ (∀ i x, P.frame i x = e x (b i)) ∧
      CovariantDerivative.ContMDiffCovariantDerivative P.connection ∞ := by
  let X (i : ι) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => e x (b i), he (b i)⟩
  have hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) univ := by
    refine ⟨?_, ?_, fun i => (X i).contMDiff.contMDiffOn⟩
    · intro x _
      exact (b.toBasis.map (e x).toLinearEquiv).linearIndependent
    · intro x _
      exact (b.toBasis.map (e x).toLinearEquiv).span_eq.ge
  have horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0 := by
    intro x i j
    rw [show X i x = e x (b i) from rfl, show X j x = e x (b j) from rfl, ho]
    exact b.inner_eq_ite i j
  obtain ⟨P, hP, hPX, hD, _⟩ := exists_parallelism_of_orthonormal_frame g X hframe horth
  refine ⟨P, hP, ?_, hD⟩
  intro i x
  rw [hPX]
  rfl

end DifferentialGeometry
