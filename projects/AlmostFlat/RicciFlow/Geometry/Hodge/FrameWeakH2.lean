/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameScalarVariational
import RicciFlow.Geometry.Hodge.FrameWeakEquation
import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart.LocalRegularity
/-!
# Actual chart H2 regularity of weak Hodge solutions

The proved scalar resolvent identification permits direct reuse of the pinned
nonsmooth scalar Laplacian-domain regularity theorem. The conclusion concerns
the actual measured ordered coefficient of the actual geometric L2 value, not
an unrelated representative or chart-equation witness. Every coefficient belongs
to the pinned partition-of-unity chart W(2,2) space with finite norm.

The constrained coefficient-mean-zero weak solution also satisfies this result:
the already-proved finite smooth correction supplies its full weak equation.
No smoothness of the unknown or coefficientwise PDE is an assumption. Positive
model dimension and positive form degree are explicit. This first H2 gain does
not by itself establish smoothness or collapse-uniform higher elliptic estimates.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Analysis.Laplacian Analysis.Sobolev.Chart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (D : CovariantDerivative I E (TangentSpace I))
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)

/-- Actual coefficients of a full weak Hodge solution have finite chart H2 norm. -/
theorem coefficient_memWkpChart_two_of_hodge_weak {k : ℕ}
    (F : FormL2 g (k + 1)) (u : FrameH1 g X (k + 1))
    (hu : ∀ β : DifferentialForm I M (k + 1),
      ⟪FrameH1.hodgeDifferential g D X hframe horth hD ht hT (k + 1) u,
        FrameH1.hodgeDifferential g D X hframe horth hD ht hT (k + 1)
          (toFrameH1 g X (k + 1) β)⟫_ℝ = ⟪F, toFormL2 g (k + 1) β⟫_ℝ)
    (v : Fin (k + 1) → ι) :
    And (MemWkpChart (I := I) 2 2
      (coefficientValueLp g X hframe horth (k + 1) v (FrameH1.value g X (k + 1) u) : M → ℝ))
      (wkpNormChart (I := I) 2 2
      (coefficientValueLp g X hframe horth (k + 1) v
        (FrameH1.value g X (k + 1) u) : M → ℝ) < ⊤) := by
  have h := laplacianDomain_memWkpChart_two g
    (coefficientH1_mem_laplacianDomain_of_hodge_weak g X hframe horth D hD ht hT F u hu v)
  rw [coefficientH1_value] at h
  exact h

/-- The actual constrained weak solution has finite chart H2 coefficient norms. -/
theorem coefficient_memWkpChart_two_of_meanZero_hodge_weak {k : ℕ}
    (F : FormL2 g (k + 1)) (u : meanZeroFrameH1 g X hframe horth (k + 1))
    (hu : ∀ w : meanZeroFrameH1 g X hframe horth (k + 1),
      meanZeroHodgeBilinear g D X hframe horth hD ht hT (k + 1) u w =
        ⟪F, FrameH1.value g X (k + 1) w⟫_ℝ)
    (v : Fin (k + 1) → ι) :
    And (MemWkpChart (I := I) 2 2
      (coefficientValueLp g X hframe horth (k + 1) v (FrameH1.value g X (k + 1) u) : M → ℝ))
      (wkpNormChart (I := I) 2 2
      (coefficientValueLp g X hframe horth (k + 1) v
        (FrameH1.value g X (k + 1) u) : M → ℝ) < ⊤) := by
  obtain ⟨a, ha⟩ := meanZero_hodgeWeakSolution_exists_smooth_correction
    g D X hframe horth hD ht hT F u hu
  exact coefficient_memWkpChart_two_of_hodge_weak g X hframe horth D hD ht hT
    (F + toFormL2 g (k + 1) (meanRepresenter g X (k + 1) a)) u
    (fun β => ha (toFrameH1 g X (k + 1) β)) v
end DifferentialGeometry.Geometry.Hodge.Frame
