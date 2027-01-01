/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.Setup

/-! Actual entropy regularity on a positive-time spatial buffer and its
measurable zero extension. The extension asserts no entropy value at time zero. -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {p : M} {δ Ccut : ℝ}

/-- Integrability of every actual entropy expression and joint measurability
on a nonempty positive-time interval and spatial buffer. No monotonicity,
entropy-volume comparison or small budget is included in this predicate. -/
def LocalEntropySetup.RegularOnBuffer (A : LocalEntropySetup g p δ Ccut)
    (n : ℕ) (Cerror R T : ℝ) : Prop :=
  letI : MeasurableSpace M := borel M
  0 < R ∧ 0 < T ∧
  (∀ x ∈ riemannianBallOf g p R, ∀ t ∈ Ioc (0 : ℝ) T,
    LocalEntropyIntegrable g n A.kernel.density A.cutoff.value δ t x) ∧
  Measurable (fun z : (Ioc (0 : ℝ) T ×ˢ riemannianBallOf g p R) =>
    A.entropy n Cerror z.val.1 z.val.2)

/-- Extend the actual entropy by zero off the specified positive-time spatial
buffer. This is an integration device, not an assertion about entropy at zero. -/
def LocalEntropySetup.bufferedEntropy (A : LocalEntropySetup g p δ Ccut)
    (n : ℕ) (Cerror R T : ℝ) (t : ℝ) (x : M) : ℝ := by
  classical
  exact if (t, x) ∈ Ioc (0 : ℝ) T ×ˢ riemannianBallOf g p R then
    A.entropy n Cerror t x else 0

theorem LocalEntropySetup.bufferedEntropy_eq (A : LocalEntropySetup g p δ Ccut)
    (n : ℕ) (Cerror R T : ℝ) {t : ℝ} {x : M}
    (ht : t ∈ Ioc (0 : ℝ) T) (hx : x ∈ riemannianBallOf g p R) :
    A.bufferedEntropy n Cerror R T t x = A.entropy n Cerror t x := by
  simp only [LocalEntropySetup.bufferedEntropy, mem_prod, ht, hx, and_self, ite_true]

/-- Buffer regularity supplies a globally measurable integration function
while retaining the actual entropy at every point of the positive-time buffer. -/
theorem LocalEntropySetup.RegularOnBuffer.measurable_bufferedEntropy
    {A : LocalEntropySetup g p δ Ccut} {n : ℕ} {Cerror R T : ℝ}
    (h : A.RegularOnBuffer n Cerror R T) :
    letI : MeasurableSpace M := borel M
    Measurable (Function.uncurry (A.bufferedEntropy n Cerror R T)) := by
  classical
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hball : MeasurableSet (riemannianBallOf g p R) :=
    (isOpen_lt (continuous_riemannianEDist g p) continuous_const).measurableSet
  exact h.2.2.2.dite measurable_const (measurableSet_Ioc.prod hball)

end CheegerJiangNaber
