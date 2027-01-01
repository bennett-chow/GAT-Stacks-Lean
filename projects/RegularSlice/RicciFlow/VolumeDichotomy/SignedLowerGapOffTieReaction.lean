/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedLowerGapOffTieDifferential
import RicciFlow.VolumeDichotomy.SignedBandRadialBounds

/-! # The actual lower-gap reaction inequality off a tie

Only diagonal scalar drift data of the genuine curvature coefficients are
inputs. Eigenvalue branches and their rotation correction are proved upstream.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set Matrix DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- The lower-gap rotation contributes at most twice the top-line rotation.
All lower denominators retain their signed values. -/
theorem lower_gap_rotation_upper_bound (μ : Fin 3 → ℝ) (D : Mat)
    (h12 : μ 1 < μ 2) (h20 : μ 2 < μ 0) (hsym : Dᵀ = D) :
    -2 * ((∑ j ∈ Finset.univ.erase (2 : Fin 3), D j 2 ^ 2 / (μ 2 - μ j)) -
      ∑ j ∈ Finset.univ.erase (1 : Fin 3), D j 1 ^ 2 / (μ 1 - μ j)) ≤
      2 * ∑ j ∈ Finset.univ.erase (0 : Fin 3), D j 0 ^ 2 / (μ 0 - μ j) := by
  have hr1 : (∑ j ∈ Finset.univ.erase (1 : Fin 3), D j 1 ^ 2 / (μ 1 - μ j)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    have hj1 := (Finset.mem_erase.mp hj).1
    apply div_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    fin_cases j <;> simp_all <;> linarith
  have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  have hsym02 : D 0 2 = D 2 0 := (congrFun (congrFun hsym 0) 2).symm
  have hcancel : D 0 2 ^ 2 / (μ 2 - μ 0) = -(D 2 0 ^ 2 / (μ 0 - μ 2)) := by
    rw [hsym02, show μ 2 - μ 0 = -(μ 0 - μ 2) by ring, div_neg]
  have hsum : 0 ≤ (∑ j ∈ Finset.univ.erase (2 : Fin 3), D j 2 ^ 2 / (μ 2 - μ j)) +
      ∑ j ∈ Finset.univ.erase (0 : Fin 3), D j 0 ^ 2 / (μ 0 - μ j) := by
    rw [h0, h2]
    norm_num only [Finset.sum_insert, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
      Finset.sum_singleton]
    rw [hcancel]
    have ha := div_nonneg (sq_nonneg (D 1 2)) (sub_pos.mpr h12).le
    have hb := div_nonneg (sq_nonneg (D 1 0)) (sub_pos.mpr (h12.trans h20)).le
    linarith
  linarith

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual scalar Q applied to the invariant gap is bounded by the
difference of its two genuine diagonal Q values, plus twice the top rotation. -/
theorem horizontal_lower_gap_offTie_Q_le_diagonal
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M) (μ : Fin 3 → ℝ)
    (hdiag : horizontalHodgeSectionalMatrix g Y x = Matrix.diagonal μ)
    (h12 : μ 1 < μ 2) (h20 : μ 2 < μ 0)
    (hdom : horizontalHodgeSectionalMatrix g Y x ∈ simpleTopProjectionDomain) :
    let A := horizontalHodgeSectionalMatrix g Y
    let c := fun y => regularizedLowerBlockGap 0 (A y)
    let Δf := fun (u : M → ℝ) => laplacian (LeviCivita g) g u x - mvfderiv I u x (gradFun g f x)
    let Q := fun (u : M → ℝ) => (1-metricScalarAt g x)*u x-Δf u
    let e := signedDifferentiationFrame g hdim x
    let K := ∑ i, ∑ j ∈ Finset.univ.erase (0 : Fin 3),
      (mvfderiv I (fun y => A y j 0) x (e i x)) ^ 2 / (μ 0-μ j)
    Q c ≤ Q (fun y => A y 2 2)-Q (fun y => A y 1 1)+2*K := by
  intro A c Δf Q e K
  have ht := horizontal_lower_gap_offTie_scalar_drift_trace g f hdim Y x μ hdiag h12 h20 hdom
  let D := fun i : Fin 4 => Matrix.of (fun j k => mvfderiv I (fun y => A y j k) x (e i x))
  have hsym (i : Fin 4) : (D i)ᵀ = D i := by
    ext j k
    change mvfderiv I (fun y => A y k j) x (e i x) =
      mvfderiv I (fun y => A y j k) x (e i x)
    have hf : (fun y => A y k j) = (fun y => A y j k) := by
      funext y
      exact (pointwiseHorizontalHodgeMatrix_isHermitian g y (fun a => Y a y)).apply j k
    exact congrArg (fun u : M → ℝ => mvfderiv I u x (e i x)) hf
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => lower_gap_rotation_upper_bound μ (D i) h12 h20 (hsym i))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  have hc : c x = μ 2-μ 1 :=
    unregularizedLowerBlockGap_at_ordered_diagonal (A x) μ hdiag h12 h20
  have hd2 : A x 2 2 = μ 2 := by
    change horizontalHodgeSectionalMatrix g Y x 2 2 = μ 2
    rw [hdiag]
    simp
  have hd1 : A x 1 1 = μ 1 := by
    change horizontalHodgeSectionalMatrix g Y x 1 1 = μ 1
    rw [hdiag]
    simp
  change (1-metricScalarAt g x)*c x-Δf c ≤
    ((1-metricScalarAt g x)*A x 2 2-Δf (fun y => A y 2 2))-
      ((1-metricScalarAt g x)*A x 1 1-Δf (fun y => A y 1 1))+2*K
  change Δf c = _ at ht
  rw [hc, hd2, hd1, ht]
  dsimp only [D, Matrix.of_apply] at hs
  nlinarith

/-- The trace defect in the reaction estimate is an actual radial Ricci
component, rather than an additional eigenvalue equation. -/
theorem horizontal_trace_defect_eq_radial_ricci
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M))
    (hY : ∀ j, Y j x = b j.succ) (μ : Fin 3 → ℝ)
    (hdiag : horizontalHodgeSectionalMatrix g Y x = Matrix.diagonal μ) :
    metricScalarAt g x - 2*(∑ k, μ k) = 2*ricciTensor g x (b 0) (b 0) := by
  have hM : horizontalHodgeSectionalMatrix g Y x =
      pointwiseHorizontalHodgeMatrix g x (fun j => b j.succ) := by
    ext i j
    simp only [horizontalHodgeSectionalMatrix, pointwiseHorizontalHodgeMatrix, hY]
  have ht := horizontal_hodge_trace_eq_half_scalar_sub_radial_ricci g x b ho
  rw [← hM, hdiag, Matrix.trace_diagonal] at ht
  linarith

theorem horizontal_trace_defect_abs_le_radial
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M))
    (hY : ∀ j, Y j x = b j.succ) (μ : Fin 3 → ℝ)
    (hdiag : horizontalHodgeSectionalMatrix g Y x = Matrix.diagonal μ)
    {R : ℝ} (hr : |ricciTensor g x (b 0) (b 0)| ≤ R) :
    |metricScalarAt g x - 2 * (∑ k, μ k)| ≤ 2*R := by
  rw [horizontal_trace_defect_eq_radial_ricci g x b ho Y hY μ hdiag, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left hr (by norm_num)

/-- The manuscript inequality Qc≤−4wc+2K with explicit error terms.
The hypotheses concern actual diagonal projected drift and the actual trace
defect, not eigenvalue reactions or chosen eigencurves. -/
theorem horizontal_lower_gap_offTie_Q_bound
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M) (μ : Fin 3 → ℝ)
    (hdiag : horizontalHodgeSectionalMatrix g Y x = Matrix.diagonal μ)
    (h12 : μ 1 < μ 2) (h20 : μ 2 < μ 0)
    (hdom : horizontalHodgeSectionalMatrix g Y x ∈ simpleTopProjectionDomain)
    (A err T : ℝ) (hμ : ∀ k, |μ k| ≤ A)
    (htrace : |metricScalarAt g x - 2 * (∑ k, μ k)| ≤ T)
    (hdata : ∀ k : Fin 3, let (i,j) := horizontalHodgePair k
      |-(laplacian (LeviCivita g) g (fun y => horizontalHodgeSectionalMatrix g Y y k k) x -
          mvfderiv I (fun y => horizontalHodgeSectionalMatrix g Y y k k) x (gradFun g f x)) -
        (2*(μ k ^ 2+μ i*μ j)-μ k)| ≤ err) :
    let B := horizontalHodgeSectionalMatrix g Y
    let c := fun y => regularizedLowerBlockGap 0 (B y)
    let Δf := fun (u : M → ℝ) => laplacian (LeviCivita g) g u x - mvfderiv I u x (gradFun g f x)
    let e := signedDifferentiationFrame g hdim x
    let K := ∑ i, ∑ j ∈ Finset.univ.erase (0 : Fin 3),
      (mvfderiv I (fun y => B y j 0) x (e i x)) ^ 2 / (μ 0-μ j)
    (1-metricScalarAt g x)*c x-Δf c ≤ -4*μ 0*c x+2*K+2*err+2*A*T := by
  intro B c Δf e K
  have hq := horizontal_lower_gap_offTie_Q_le_diagonal g f hdim Y x μ hdiag h12 h20 hdom
  have hc : c x = μ 2-μ 1 :=
    unregularizedLowerBlockGap_at_ordered_diagonal (B x) μ hdiag h12 h20
  have hd2 : B x 2 2 = μ 2 := by
    change horizontalHodgeSectionalMatrix g Y x 2 2 = μ 2
    rw [hdiag]
    simp
  have hd1 : B x 1 1 = μ 1 := by
    change horizontalHodgeSectionalMatrix g Y x 1 1 = μ 1
    rw [hdiag]
    simp
  have he2 := (abs_le.mp (hdata 2)).2
  have he1 := (abs_le.mp (hdata 1)).1
  change -(Δf (fun y => B y 2 2)) - (2*(μ 2 ^ 2+μ 0*μ 1)-μ 2) ≤ err at he2
  change -err ≤ -(Δf (fun y => B y 1 1)) - (2*(μ 1 ^ 2+μ 2*μ 0)-μ 1) at he1
  have hT : 0 ≤ T := (abs_nonneg _).trans htrace
  simp only [Fin.sum_univ_three] at htrace
  have htlo := (abs_le.mp htrace).1
  have hgap : μ 2-μ 1 ≤ 2*A := by
    have h2 := (abs_le.mp (hμ 2)).2
    have h1 := (abs_le.mp (hμ 1)).1
    linarith
  have hp1 := mul_nonneg
    (show 0 ≤ T+metricScalarAt g x-2*(μ 0+μ 1+μ 2) by linarith) (sub_pos.mpr h12).le
  have hp2 := mul_nonneg hT (show 0 ≤ 2*A-(μ 2-μ 1) by linarith)
  have htp : (2*(μ 0+μ 1+μ 2)-metricScalarAt g x)*(μ 2-μ 1) ≤ 2*A*T := by
    nlinarith [hp1,hp2]
  change (1-metricScalarAt g x)*c x-Δf c ≤
    ((1-metricScalarAt g x)*B x 2 2-Δf (fun y => B y 2 2))-
      ((1-metricScalarAt g x)*B x 1 1-Δf (fun y => B y 1 1))+2*K at hq
  rw [hc, hd2, hd1] at hq
  rw [hc]
  nlinarith [hq,he2,he1,htp]

end RicciFlow.VolumeDichotomy
