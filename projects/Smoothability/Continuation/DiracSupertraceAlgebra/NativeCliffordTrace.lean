import Continuation.DiracSupertraceAlgebra.MatrixTrace
import Smoothability.Topology.TangentSymbolAlgebra

/-! Exact supertraces for the original negative tangent Clifford convention. -/
noncomputable section
open scoped Manifold ContDiff Matrix
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
local notation "SpinFour" => spinGroup (TauCeti.realCliffordForm 4 0)

private theorem trace_comp_two (A B C : Matrix (Fin 4) (Fin 4) ℂ) :
    LinearMap.trace ℂ S ((Matrix.toLin' A).comp
      ((Matrix.toLin' B).comp (Matrix.toLin' C))) = Matrix.trace (A * B * C) := by
  rw [← LinearMap.comp_assoc, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul,
    Matrix.trace_toLin'_eq]

private theorem trace_comp_four (A B C D E : Matrix (Fin 4) (Fin 4) ℂ) :
    LinearMap.trace ℂ S ((Matrix.toLin' A).comp
      ((Matrix.toLin' B).comp ((Matrix.toLin' C).comp
        ((Matrix.toLin' D).comp (Matrix.toLin' E))))) =
      Matrix.trace (A * B * C * D * E) := by
  simp only [← Matrix.toLin'_mul, Matrix.trace_toLin'_eq, mul_assoc]

private theorem negative_comp_two (A B : S →ₗ[ℂ] S) :
    (((-Complex.I) • A).comp ((-Complex.I) • B)) = -(A.comp B) := by
  simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul,
    neg_mul_neg, Complex.I_mul_I, neg_one_smul]

private theorem negative_comp_four (A B C D : S →ₗ[ℂ] S) :
    (((-Complex.I) • A).comp (((-Complex.I) • B).comp
      (((-Complex.I) • C).comp ((-Complex.I) • D)))) =
      A.comp (B.comp (C.comp D)) := by
  rw [← LinearMap.comp_assoc, negative_comp_two, negative_comp_two]
  simp only [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, LinearMap.comp_assoc]

private theorem negative_trace_two (v w : Fin 4 → ℝ) :
    LinearMap.trace ℂ S ((Matrix.toLin' chirality).comp
      (((-Complex.I) • Matrix.toLin' (symbol v)).comp
        ((-Complex.I) • Matrix.toLin' (symbol w)))) = 0 := by
  rw [negative_comp_two, LinearMap.comp_neg, map_neg, trace_comp_two,
    trace_chirality_symbol_mul, neg_zero]

private theorem negative_trace_four (ξ : Matrix (Fin 4) (Fin 4) ℝ) :
    LinearMap.trace ℂ S ((Matrix.toLin' chirality).comp
      (((-Complex.I) • Matrix.toLin' (symbol (ξ 0))).comp
        (((-Complex.I) • Matrix.toLin' (symbol (ξ 1))).comp
          (((-Complex.I) • Matrix.toLin' (symbol (ξ 2))).comp
            ((-Complex.I) • Matrix.toLin' (symbol (ξ 3))))))) =
      -4 * ((Matrix.det ξ : ℝ) : ℂ) := by
  rw [negative_comp_four, trace_comp_four, trace_chirality_four_symbols]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M) (x : M)

/-- Two actual negative tangent Clifford factors have zero original supertrace. -/
theorem trace_chirality_tangentClifford_two (v w : TangentSpace I x) :
    let Γ : s.spinorCore.Fiber x →ₗ[ℂ] s.spinorCore.Fiber x := Matrix.toLin' chirality
    let C := s.tangentCliffordFiber x
    LinearMap.trace ℂ (s.spinorCore.Fiber x) (Γ.comp ((C v).comp (C w))) = 0 := by
  let e := (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame
  exact negative_trace_two (e.symm v) (e.symm w)

/-- Four actual negative tangent Clifford factors retain the exact original orientation sign. -/
theorem trace_chirality_tangentClifford_four (v : Fin 4 → TangentSpace I x) :
    let Γ : s.spinorCore.Fiber x →ₗ[ℂ] s.spinorCore.Fiber x := Matrix.toLin' chirality
    let C := s.tangentCliffordFiber x
    let e := (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame
    LinearMap.trace ℂ (s.spinorCore.Fiber x)
      (Γ.comp ((C (v 0)).comp ((C (v 1)).comp ((C (v 2)).comp (C (v 3)))))) =
        -4 * ((Matrix.det (fun i => e.symm (v i)) : ℝ) : ℂ) := by
  let e := (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame
  exact negative_trace_four (fun i => e.symm (v i))

end Smoothability.TangentSpinLift
