import Continuation.DiracCurvatureSymbol.All
import Smoothability.Topology.TangentCliffordContraction

/-! Frame independence of the original double Clifford curvature contraction. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff Matrix
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
private local instance spinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance spinorSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)

/-- The double original Clifford contraction of any bilinear spinor-valued map
is independent of the actual quadratic metric frame. -/
theorem tangentClifford_double_contraction_frame_independent (x : M)
    (e f : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap))
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] s.spinorCore.Fiber x) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      s.tangentCliffordFiber x (e (Pi.single i 1))
        (s.tangentCliffordFiber x (e (Pi.single j 1))
          (A (e (Pi.single i 1)) (e (Pi.single j 1))))) =
    ∑ i : Fin 4, ∑ j : Fin 4,
      s.tangentCliffordFiber x (f (Pi.single i 1))
        (s.tangentCliffordFiber x (f (Pi.single j 1))
          (A (f (Pi.single i 1)) (f (Pi.single j 1)))) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let C := fun v : TangentSpace I x => (s.tangentCliffordFiber x v).restrictScalars ℝ
  let L : TangentSpace I x →ₗ[ℝ] s.spinorCore.Fiber x :=
    ∑ j : Fin 4, (C (f (Pi.single j 1))).comp (A.flip (f (Pi.single j 1)))
  have hL (u : TangentSpace I x) : L u =
      ∑ j : Fin 4, s.tangentCliffordFiber x (f (Pi.single j 1))
        (A u (f (Pi.single j 1))) := by
    simp only [L, C, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      LinearMap.restrictScalars_apply]
  have hin (u : TangentSpace I x) := s.tangentClifford_contraction_frame_independent
    x e f (A u).toContinuousLinearMap
  have hout := s.tangentClifford_contraction_frame_independent x e f L.toContinuousLinearMap
  simp only [LinearMap.coe_toContinuousLinearMap', hL, map_sum] at hout hin
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4,
        s.tangentCliffordFiber x (e (Pi.single i 1))
          (s.tangentCliffordFiber x (f (Pi.single j 1))
            (A (e (Pi.single i 1)) (f (Pi.single j 1)))) := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [map_sum] using congrArg (s.tangentCliffordFiber x (e (Pi.single i 1)))
        (hin (e (Pi.single i 1)))
    _ = _ := hout

variable [T2Space M]
private local instance spinorFinite (x : M) : FiniteDimensional ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℝ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance smoothConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
  s.spinConnection_contMDiff

/-- Every actual quadratic metric frame computes the original Dirac curvature endomorphism. -/
theorem spinCurvatureEndomorphism_in_frame (x : M)
    (e : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) (z : s.spinorCore.Fiber x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.spinCurvatureEndomorphism x z = (1 / 2 : ℝ) •
      ∑ i : Fin 4, ∑ j : Fin 4,
        s.tangentCliffordFiber x (e (Pi.single i 1))
          (s.tangentCliffordFiber x (e (Pi.single j 1))
            (s.spinConnection.curvatureTensor x (e (Pi.single i 1))
              (e (Pi.single j 1)) z)) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  dsimp only
  let c := s.smoothFrameLiftCover
  let hx := c.mem_cover x
  let f := s.projectedFrameAt (c.localSection x ⟨x, hx⟩) x (c.localSection_proj x ⟨x, hx⟩)
  let A : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] s.spinorCore.Fiber x :=
    (s.spinConnection.curvatureTensor x).compr₂ (LinearMap.applyₗ z)
  rw [spinCurvatureEndomorphism, spinCurvatureEndomorphismInChart_apply]
  apply congrArg (fun q : s.spinorCore.Fiber x => (1 / 2 : ℝ) • q)
  have hf (i : Fin 4) : c.frameColumn x i x = f (Pi.single i 1) :=
    c.frameColumn_on x i x hx
  have h := s.tangentClifford_double_contraction_frame_independent x f e A
  change (∑ i : Fin 4, ∑ j : Fin 4,
    s.tangentCliffordFiber x (c.frameColumn x i x)
      (s.tangentCliffordFiber x (c.frameColumn x j x)
        (A (c.frameColumn x i x) (c.frameColumn x j x)))) = _
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hf, hf]

end Smoothability.TangentSpinLift
