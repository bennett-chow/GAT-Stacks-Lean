/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.PowerSolution

/-! # The smooth representative of the selected Dirichlet inverse

For compact forcing the variational inverse itself has a smooth representative
on the whole open manifold. Its bilinear pairing with compact data is symmetric.
This allows transposition against solutions whose test need not vanish near an
isolated deleted point.
-/

noncomputable section
open Bundle Set Manifold MeasureTheory Filter
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Analysis.Sobolev.Euclidean

namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] [Nonempty M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "μ" => riemannianVolumeMeasure I₄ M g
local notation "V₄" => EuclideanSpace ℝ ι
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "D" => dirichletTestFields (univ : Set M)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (F : MeasurableTangentFrame g) (h : PositiveSolitonChart g f)

/-- Undo the numerical Hilbert-space coordinates and the half-density weight. -/
def liftL2Field (u : Lp V₄ 2 μ) (x : M) : TangentSpace I₄ x :=
  Real.exp (-(f x / 2)) • F.fromCoords x (u x)

omit [Nonempty M] in
theorem liftL2Field_inner (u : Lp V₄ 2 μ) (x : M) (w : TangentSpace I₄ x) :
    g.inner x (liftL2Field (f := f) F u x) w =
      Real.exp (-(f x/2)) * inner ℝ (u x) (F.coords x w) := by
  simp only [liftL2Field, map_smul, smul_apply, smul_eq_mul, F.fromCoords_pairing]

omit [Nonempty M] in
theorem liftL2Field_integral (u : Lp V₄ 2 μ) (P : D) :
    (∫ x, Real.exp (f x) * g.inner x (liftL2Field (f := f) F u x) (P.val x) ∂μ) =
      inner ℝ u (F.valueL2 f P) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have hP := (F.weightedCoords_memLp f P.val (dirichletTestFields_hasCompactSupport P)).coeFn_toLp
  filter_upwards [hP] with x hx
  rw [MeasurableTangentFrame.valueL2, hx, real_inner_smul_right, liftL2Field_inner,
    ← mul_assoc, ← Real.exp_add, show f x + -(f x / 2) = f x / 2 by ring]

private theorem compact_graph_smooth (Q : D) :
    let u := (compactDataSolution F h Q).1
    ∃ S : Vec, (∀ x, weightedVectorLaplacian g (-f) S x = Q.val x) ∧
      ∀ᵐ x ∂μ, S x = liftL2Field (f := f) F u x := by
  let Z := compactDataSolution F h Q
  let V := liftL2Field (f := f) F Z.1
  have hm (W : Vec) : Measurable (fun x => g.inner x (V x) (W x)) := by
    change Measurable (fun x => g.inner x (liftL2Field (f := f) F Z.1 x) (W x))
    simp_rw [liftL2Field_inner]
    exact (Real.measurable_exp.comp (f.contMDiff.continuous.measurable.div_const 2).neg).mul
      ((Lp.stronglyMeasurable Z.1).measurable.inner (F.measurable_coords W))
  have heq (W : Vec) (hW : HasCompactSupport W) :
      (∫ x, Real.exp (f x) * g.inner x (V x) (weightedVectorLaplacian g (-f) W x) ∂μ) =
        ∫ x, Real.exp (f x) * g.inner x (Q.val x) (W x) ∂μ := by
    let W' : D := ⟨W, tsupport W, hW, subset_univ _,
      fun _ hx => image_eq_zero_of_notMem_tsupport hx⟩
    let T := dirichletTestLaplacian g (-f) W'
    have hstar := (liftL2Field_integral F Z.1 T).trans (compactDataSolution_testLaplacian F h Q W')
    convert hstar using 1
    apply integral_congr_ae
    exact .of_forall fun x => by
      change Real.exp (f x) * g.inner x (V x) (weightedVectorLaplacian g (-f) W x) =
        Real.exp (f x) * g.inner x (V x) (T.val x)
      rw [show T.val x = weightedVectorLaplacian g (-f) W x from
        weightedVectorLaplacianSection_apply g _ W x]
  obtain ⟨S, hS⟩ := smooth_distributional_connection_solution g (-f) Q.val V hm
    (fun W hW => by simpa using heq W hW) (by
      intro p Ω hΩ hK hs _ _ _ X hX Y
      obtain ⟨w, -⟩ := graph_component_memW1p F f p hΩ hK hs Y X hX (compactDataSolution_mem F h Q)
      apply (MemW1p_congr_ae hΩ _).mp w.memW1p
      have hval := chartRestrictionLp_coeFn g p hΩ.measurableSet hK hs 2 (componentL2 F f Y Z.1)
      have hrep : componentL2 F f Y Z.1 =ᵐ[μ] fun x => g.inner x (V x) (Y.val x) := by
        filter_upwards [componentL2_ae F f Y Z.1] with x hx
        rw [hx]
        exact (congrArg (fun a => Real.exp (-(f x / 2)) * a) (real_inner_comm _ _)).trans
          (liftL2Field_inner F Z.1 x (Y.val x)).symm
      exact hval.trans (ae_chartInverse_of_ae g p hΩ.measurableSet hK hs hrep))
  refine ⟨S, pointwise_vector_equation_from_tests S Q.val (fun W hW => ?_), hS⟩
  exact (integral_congr_ae (hS.mono fun x hx => by rw [hx])).trans (heq W hW)

/-- The genuine smooth zero-boundary variational inverse on compact data.
With the outward-potential convention the inverse is symmetric in weight
`exp(f) dvol`. -/
theorem PositiveSolitonChart.exists_smooth_dirichlet_inverse (h : PositiveSolitonChart g f) :
    ∃ S : D → Vec, (∀ Q x, weightedVectorLaplacian g (-f) (S Q) x = Q.val x) ∧
      ∀ P Q, (∫ x, Real.exp (f x) * g.inner x (S P x) (Q.val x) ∂μ) =
        ∫ x, Real.exp (f x) * g.inner x (S Q x) (P.val x) ∂μ := by
  obtain ⟨F⟩ := exists_measurableTangentFrame g
  choose S heq hS using compact_graph_smooth F h
  have hpair (P Q : D) : (∫ x, Real.exp (f x) * g.inner x (S P x) (Q.val x) ∂μ) =
      inner ℝ (compactDataSolution F h P).1 (F.valueL2 f Q) :=
    (integral_congr_ae ((hS P).mono fun x hx => by rw [hx])).trans (liftL2Field_integral F _ Q)
  refine ⟨S, heq, fun P Q => ?_⟩
  rw [hpair, hpair]
  have hp := compactDataSolution_graphTest F h P (compactDataSolution_mem F h Q)
  have hq := compactDataSolution_graphTest F h Q (compactDataSolution_mem F h P)
  rw [real_inner_comm] at hp
  rw [real_inner_comm (F.valueL2 f P) _, real_inner_comm (F.valueL2 f Q) _] at *
  linarith

end BryantBlueprint
