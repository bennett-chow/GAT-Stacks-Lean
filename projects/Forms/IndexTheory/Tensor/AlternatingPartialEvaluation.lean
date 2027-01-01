import DifferentialGeometry.Tensor.Multilinear.BundleCurry
import IndexTheory.Geometry.MetricFormTensorPairing

/-! # Smooth partial evaluation of a tensor in any number of slots -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace ContinuousMultilinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Evaluate the first `r` arguments, leaving `s` arguments free. The index
`s+r` makes recursive evaluation type-correct without truncated subtraction. -/
def partialLeftFin (s : ℕ) : (r : ℕ) →
    ContinuousMultilinearMap ℝ (fun _ : Fin (s + r) => V) ℝ →
    (Fin r → V) → ContinuousMultilinearMap ℝ (fun _ : Fin s => V) ℝ
  | 0, T, _ => T
  | r + 1, T, v => partialLeftFin s r (T.curryLeft (v 0)) (Fin.tail v)

/-- Evaluation of the remaining slots is the original tensor evaluated on the
concatenated arguments, with the canonical addition transport. -/
theorem partialLeftFin_apply (s r : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (s + r) => V) ℝ)
    (v : Fin r → V) (w : Fin s → V) :
    partialLeftFin s r T v w =
      T (fun i => Fin.append v w (Fin.cast (Nat.add_comm s r) i)) := by
  induction r with
  | zero =>
    change T w = _
    congr 1
    funext i
    rw [show Fin.cast (Nat.add_comm s 0) i = Fin.natAdd 0 i from Fin.ext (by simp),
      Fin.append_right]
  | succ r ih =>
    rw [partialLeftFin, ih, ContinuousMultilinearMap.curryLeft_apply]
    congr 1
    funext i
    cases i using Fin.cases with
    | zero =>
      rw [show Fin.cast (Nat.add_comm s (r+1)) 0 = (0 : Fin (r+1)).castAdd s from
        Fin.ext rfl, Fin.append_left]
      rfl
    | succ i =>
      simp only [Fin.cons_succ]
      by_cases hi : (i : ℕ) < r
      · rw [show Fin.cast (Nat.add_comm s r) i = (⟨i, hi⟩ : Fin r).castAdd s from
          Fin.ext rfl, Fin.append_left]
        rw [show Fin.cast (Nat.add_comm s (r+1)) i.succ =
          (⟨i, hi⟩ : Fin r).succ.castAdd s from Fin.ext rfl, Fin.append_left]
        rfl
      · let j : Fin s := ⟨(i : ℕ) - r, by
          have hil : (i : ℕ) < s + r := i.isLt
          omega⟩
        rw [show Fin.cast (Nat.add_comm s r) i = Fin.natAdd r j from
          Fin.ext (by dsimp [j]; omega), Fin.append_right]
        rw [show Fin.cast (Nat.add_comm s (r+1)) i.succ = Fin.natAdd (r+1) j from
          Fin.ext (by dsimp [j]; omega), Fin.append_right]
end ContinuousMultilinearMap

namespace ContinuousAlternatingMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Partial evaluation in the first slots preserves alternation in the free slots. -/
def partialLeftFin (s : ℕ) : (r : ℕ) →
    (V [⋀^Fin (s+r)]→L[ℝ] ℝ) → (Fin r → V) → (V [⋀^Fin s]→L[ℝ] ℝ)
  | 0, T, _ => T
  | r + 1, T, v => partialLeftFin s r (T.curryLeft (v 0)) (Fin.tail v)

/-- The alternating and multilinear partial evaluations agree. -/
theorem toContinuousMultilinearMap_partialLeftFin (s r : ℕ)
    (T : V [⋀^Fin (s+r)]→L[ℝ] ℝ) (v : Fin r → V) :
    (partialLeftFin s r T v).toContinuousMultilinearMap =
      ContinuousMultilinearMap.partialLeftFin s r T.toContinuousMultilinearMap v := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih (T.curryLeft (v 0)) (Fin.tail v)

/-- Evaluation is concatenation of the prescribed and remaining slots. -/
theorem partialLeftFin_apply (s r : ℕ)
    (T : V [⋀^Fin (s+r)]→L[ℝ] ℝ) (v : Fin r → V) (w : Fin s → V) :
    partialLeftFin s r T v w =
      T (fun i => Fin.append v w (Fin.cast (Nat.add_comm s r) i)) := by
  change (partialLeftFin s r T v).toContinuousMultilinearMap w = _
  rw [toContinuousMultilinearMap_partialLeftFin, ContinuousMultilinearMap.partialLeftFin_apply]
  rfl
end ContinuousAlternatingMap

namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth tensor fields remain smooth after evaluating any fixed number of
slots on smooth local vector fields. No global frame is required. -/
theorem contMDiffOn_multilinear_partialLeftFin (s r : ℕ) {U : Set M}
    (T : ∀ x : M, Bundle.continuousMultilinearMap ℝ (s+r) E (TangentSpace I) x)
    (v : Fin r → ∀ x : M, TangentSpace I x)
    (hT : ContMDiffOn I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin (s+r) => E) ℝ)) ∞
      (fun x => (⟨x, T x⟩ : TotalSpace (ContinuousMultilinearMap ℝ (fun _ : Fin (s+r) => E) ℝ)
        (Bundle.continuousMultilinearMap ℝ (s+r) E (TangentSpace I)))) U)
    (hv : ∀ i, ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (v i x)) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ)) ∞
      (fun x => (⟨x, ContinuousMultilinearMap.partialLeftFin s r (T x) (fun i => v i x)⟩ :
        TotalSpace (ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ)
          (Bundle.continuousMultilinearMap ℝ s E (TangentSpace I)))) U := by
  induction r with
  | zero => exact hT
  | succ r ih =>
    exact ih (fun x => (T x).curryLeft (v 0 x)) (fun i x => v i.succ x)
      (hT.multilinear_bundle_curry_left.clm_bundle_apply (hv 0)) (fun i => hv i.succ)
omit [FiniteDimensional ℝ E] in
/-- Alternating fields remain locally smooth after arbitrary finite partial evaluation. -/
theorem contMDiffOn_alternating_partialLeftFin (s r : ℕ) {U : Set M}
    (T : ∀ x : M, TangentSpace I x [⋀^Fin (s+r)]→L[ℝ] ℝ)
    (v : Fin r → ∀ x : M, TangentSpace I x)
    (hT : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin (s+r)]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin (s+r)]→L[ℝ] ℝ) x (T x)) U)
    (hv : ∀ i, ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (v i x)) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin s]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin s]→L[ℝ] ℝ) x
        (ContinuousAlternatingMap.partialLeftFin s r (T x) (fun i => v i x))) U := by
  induction r with
  | zero => exact hT
  | succ r ih =>
    exact ih (fun x => (T x).curryLeft (v 0 x)) (fun i x => v i.succ x)
      ((ContinuousAlternatingMap.contMDiffOn_curryLeft (T) hT).clm_bundle_apply (hv 0))
      (fun i => hv i.succ)
end DifferentialGeometry
