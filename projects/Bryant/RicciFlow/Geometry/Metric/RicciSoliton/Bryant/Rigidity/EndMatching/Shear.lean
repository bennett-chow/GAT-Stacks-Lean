/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.ScalarResidual
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.LaplacianBound

/-! # Intrinsic smallness of the tangential trace-free Ricci tensor -/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open BryantComparison
namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T2Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Positive unit normal of the actual regular potential level. -/
def normalVector (x : Euc 4) : TangentSpace I₄ (C.chart x) :=
  (√(1 - metricScalarAt g (C.chart x)))⁻¹ • gradFun g f (C.chart x)

/-- Intrinsic trace-free tangential Ricci on the level, evaluated on two tangent vectors. -/
def tangentialShear (x : Euc 4) (v w : TangentSpace I₄ (C.chart x)) : ℝ :=
  let p := C.chart x
  ricciTensor g p v w - (metricScalarAt g p - ricciTensor g p (C.normalVector x)
    (C.normalVector x)) / 3 * g.inner p v w

/-- Output of angular isotropy. Its constants are uniform over an entire level. -/
def TangentialRicciSmall : Prop :=
  ∃ K > 0, ∃ a > 0, ∃ S : ℝ, ∀ x : Euc 4, S < ‖x‖ →
    ∀ v w : TangentSpace I₄ (C.chart x),
      g.inner (C.chart x) (gradFun g f (C.chart x)) v = 0 →
      g.inner (C.chart x) (gradFun g f (C.chart x)) w = 0 →
      |C.tangentialShear x v w| ≤ K * Real.exp (-a * ‖x‖) *
        √(g.inner (C.chart x) v v) * √(g.inner (C.chart x) w w)

/-- Quantitative chart bounds needed for contraction of two derivatives: inverse
ellipticity and the first Gram derivative have fixed polynomial growth. -/
def PolynomialMetricBounds : Prop :=
  ∃ m : ℕ, ∃ S : ℝ, ∀ x : Euc 4, S < ‖x‖ → C.gramDerivativeNorm x ≤ ‖x‖ ^ m ∧
    ∀ v : Euc 4, ‖v‖ ^ 2 ≤ ‖x‖ ^ m * C.gram x v v

/-- The three tangential matrix directions of the intrinsic energy use exactly the
norm and normal in the angular isotropy conclusion. -/
theorem shearEnergy_le [T3Space M] {x : Euc 4}
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ (C.chart x)))
    (hb : IsMetricOrthonormal g (C.chart x) b) {q : ℝ} (hX : gradFun g f (C.chart x) = q • b 0)
    (hn : C.normalVector x = b 0) {e : ℝ} (he : 0 ≤ e)
    (hS : ∀ v w : TangentSpace I₄ (C.chart x), g.inner _ (gradFun g f (C.chart x)) v = 0 →
      g.inner _ (gradFun g f (C.chart x)) w = 0 →
      |C.tangentialShear x v w| ≤ e * √(g.inner _ v v) * √(g.inner _ w w)) :
    0 ≤ shearEnergy g (C.chart x) b ∧ shearEnergy g (C.chart x) b ≤ 9 * e ^ 2 := by
  have ht (i : Fin 3) : g.inner _ (gradFun g f (C.chart x)) (b i.succ) = 0 := by
    rw [hX]
    simp [map_smul, hb 0 i.succ, Ne.symm (Fin.succ_ne_zero i)]
  have hentry (i j : Fin 3) : |levelShear (ricciMatrix g (C.chart x) b) i j| ≤ e := by
    have hh := hS (b i.succ) (b j.succ) (ht i) (ht j)
    let A := ricciMatrix g (C.chart x) b
    have htrace : (A.submatrix Fin.succ Fin.succ).trace = metricScalarAt g (C.chart x) - A 0 0 := by
      rw [← ricciMatrix_trace g (C.chart x) b hb]
      change (∑ k : Fin 3, A k.succ k.succ) = (∑ k : Fin 4, A k k) - A 0 0
      rw [Fin.sum_univ_succ (n := 3)]
      ring
    change |A i.succ j.succ - (if i = j then (A.submatrix Fin.succ Fin.succ).trace / 3 else 0)| ≤ e
    rw [htrace]
    simp only [tangentialShear, hn, hb i.succ i.succ, hb j.succ j.succ, hb i.succ j.succ,
      ite_true, Real.sqrt_one, mul_one, Fin.succ_inj] at hh
    split_ifs at hh ⊢ <;> simpa [A, ricciMatrix] using hh
  constructor
  · exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  · have hs : ∀ i j : Fin 3, (levelShear (ricciMatrix g (C.chart x) b) i j) ^ 2 ≤ e ^ 2 :=
      fun i j => (sq_le_sq₀ (abs_nonneg _) he).mpr (hentry i j) |>.trans_eq' (sq_abs _)
    calc
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, e ^ 2 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hs i j))
      _ = _ := by simp; ring

end BryantBlueprint.NormalEndChart
