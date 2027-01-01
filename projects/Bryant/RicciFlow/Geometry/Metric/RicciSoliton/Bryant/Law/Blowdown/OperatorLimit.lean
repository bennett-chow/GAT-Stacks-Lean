/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.CoordinateOperator
import Mathlib.Topology.Instances.Matrix

/-! # Continuity of the geometric Lichnerowicz operator in fixed spatial jets

All derivatives below are spatial covariant jets in a fixed tangent basis.
The inverse metric is derived from the convergent Gram matrices. In particular
none of the hypotheses assumes convergence of the heat operator itself.
-/

noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold Matrix
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
namespace BryantLaw
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
local notation "Metric" => SmoothRiemannianMetric I M
local notation "Two" => Tensor0SField (I := I) (M := M) (n := ∞) 2

/-- Metric Gram matrix in an arbitrary tangent basis. -/
def basisGram (g : Metric) {x : M} {ι : Type*} (b : Module.Basis ι ℝ (TangentSpace I x)) :
    Matrix ι ι ℝ := Matrix.of fun i j => g.inner x (b i) (b j)

/-- The genuine matrix inverse of the Gram matrix, used as a two-index array. -/
def inverseBasisGram (g : Metric) {x : M} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x)) : Matrix ι ι ℝ := (basisGram g b)⁻¹

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem basisGram_det_ne_zero (g : Metric) {x : M} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I x)) :
    (basisGram g b).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := basisGram g b)).mpr hdet
  let w := ∑ i, c i • b i
  have hw : w = 0 := by
    apply eq_of_inner_basis_eq g x b
    intro i
    rw [g.symm x w (b i), g.symm x 0 (b i), map_zero]
    change g.inner x (b i) (∑ j, c j • b j) = 0
    rw [map_sum]
    have hsum : ∀ j, g.inner x (b i) (c j • b j) = basisGram g b i j * c j := by
      intro j
      rw [map_smul, smul_eq_mul]
      exact mul_comm ..
    simp_rw [hsum]
    exact congrFun hv i
  apply hc
  funext i
  exact Fintype.linearIndependent_iff.mp b.linearIndependent c hw i

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem basisGram_inverse (g : Metric) {x : M} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    MetricInverseInBasis g x b (inverseBasisGram g b) := by
  have hu := isUnit_iff_ne_zero.mpr (basisGram_det_ne_zero g b)
  intro i j
  constructor
  · exact (congrArg (fun D : Matrix ι ι ℝ => D i j)
      (Matrix.nonsing_inv_mul (basisGram g b) hu)).trans Matrix.one_apply
  · exact (congrArg (fun D : Matrix ι ι ℝ => D i j)
      (Matrix.mul_nonsing_inv (basisGram g b) hu)).trans Matrix.one_apply

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem gram_inverse_tendsto {α : Type*} {L : Filter α} {g : α → Metric} {G : Metric}
    {x : M} {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I x))
    (h : ∀ i j, Tendsto (fun a => (g a).inner x (b i) (b j)) L (𝓝 (G.inner x (b i) (b j)))) :
    Tendsto (fun a => inverseBasisGram (g a) b) L (𝓝 (inverseBasisGram G b)) := by
  have hG : Tendsto (fun a => basisGram (g a) b) L (𝓝 (basisGram G b)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i j
  have hd : ContinuousAt Ring.inverse (basisGram G b).det := by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv by funext a; exact Ring.inverse_eq_inv a]
    exact continuousAt_inv₀ (basisGram_det_ne_zero G b)
  exact (continuousAt_matrix_inv _ hd).tendsto.comp hG

/-- The Ricci contraction converges whenever the metric and the covariant
Riemann tensor converge in a fixed basis. -/
theorem ricciTensor_tendsto_of_rm04 {α : Type*} {L : Filter α} (g : α → Metric) (G : Metric)
    (x : M) {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ (TangentSpace I x))
    (hg : ∀ i j, Tendsto (fun a => (g a).inner x (b i) (b j)) L (𝓝 (G.inner x (b i) (b j))))
    (u v : TangentSpace I x)
    (hR : ∀ i j, Tendsto (fun a => metricRm04StandardAt (g a) x (b i) u v (b j)) L
      (𝓝 (metricRm04StandardAt G x (b i) u v (b j)))) :
    Tendsto (fun a => ricciTensor (g a) x u v) L (𝓝 (ricciTensor G x u v)) := by
  classical
  let := Fintype.ofFinite ι
  have hform (m : Metric) : ricciTensor m x u v = ∑ i, ∑ j, inverseBasisGram m b i j *
      metricRm04StandardAt m x (b i) u v (b j) := by
    rw [ricciTensor_apply, linearMap_trace_eq_sum_inv_inner_apply m x b _ (basisGram_inverse m b)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [metricRm04StandardAt_eq_inner_riemannOp, ricciEndo_apply, m.symm x (b j)]
  have hZ (i j) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (gram_inverse_tendsto b hg) i) j
  simp_rw [hform]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hZ i j).mul (hR i j)

/-- Convergence of spatial jets implies convergence of each tested component
of the Lichnerowicz operator. The filter may include a varying time parameter.
The basis and the two vectors at which the equation is tested are fixed. -/
theorem lichnerowiczValue_tendsto {α : Type*} {L : Filter α} (g : α → Metric) (G : Metric)
    (A : α → Two) (U : Two) (x : M) {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x)
    (hg : ∀ i j, Tendsto (fun a => (g a).inner x (b i) (b j)) L (𝓝 (G.inner x (b i) (b j))))
    (hD : ∀ i j, Tendsto (fun a => iterCov (g a) 2 (A a) 2 x (vec4 (I := I) (b i) (b j) u v))
      L (𝓝 (iterCov G 2 U 2 x (vec4 (I := I) (b i) (b j) u v))))
    (hR : ∀ i j, Tendsto (fun a => metricRm04StandardAt (g a) x u (b i) (b j) v) L
      (𝓝 (metricRm04StandardAt G x u (b i) (b j) v)))
    (hA : ∀ w z : TangentSpace I x, Tendsto (fun a => A a x (vec2 (I := I) w z)) L
      (𝓝 (U x (vec2 (I := I) w z))))
    (hRic : ∀ w z : TangentSpace I x, Tendsto (fun a => ricciTensor (g a) x w z) L
      (𝓝 (ricciTensor G x w z))) :
    Tendsto (fun a => lichnerowiczValue (g a) (A a) x u v) L (𝓝 (lichnerowiczValue G U x u v)) := by
  classical
  let := Fintype.ofFinite ι
  have hform (m : Metric) (B : Two) : lichnerowiczValue m B x u v = contractionPolynomial
      (inverseBasisGram m b) (fun i j => iterCov m 2 B 2 x (vec4 (I := I) (b i) (b j) u v))
      (fun i j => metricRm04StandardAt m x u (b i) (b j) v)
      (fun i j => B x (vec2 (I := I) (b i) (b j)))
      (fun j => ricciTensor m x u (b j)) (fun i => B x (vec2 (I := I) (b i) v))
      (fun j => ricciTensor m x v (b j)) (fun i => B x (vec2 (I := I) u (b i))) := by
    obtain ⟨e,he⟩ := Tensor0SBundle.exists_orthonormal_basis m x
    rw [lichnerowiczValue_eq_frame m B x e he]
    exact frameLichnerowicz_fixed_basis m B e he b _ (basisGram_inverse m b) u v
  have hZ (i j) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (gram_inverse_tendsto b hg) i) j
  simp_rw [hform, contractionPolynomial]
  apply Tendsto.sub
  · apply Tendsto.sub
    · apply Tendsto.add
      · exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
          (hZ i j).mul (hD i j)
      · apply tendsto_const_nhds.mul
        exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
          tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ =>
          (((hZ i k).mul (hZ j l)).mul (hR i j)).mul (hA (b k) (b l))
    · exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((hZ i j).mul (hRic u (b j))).mul (hA (b i) v)
  · exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((hZ i j).mul (hRic v (b j))).mul (hA u (b i))

end BryantLaw
