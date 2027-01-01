/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.NormalizedPatchSystem
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ChartWeakEquation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.PatchLifting
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.PatchFrames
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.SmoothRepresentative
import DifferentialGeometry.Analysis.Elliptic.MetricEllipticCoeff

/-! # Interior elliptic regularity for the weighted tangent connection equation -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension DifferentialGeometry.Tensor.Coordinates
open DeGiorgi

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] [Nonempty M]
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "V₄" => EuclideanSpace ℝ ι
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "D" => dirichletTestFields (univ : Set M)
local notation "iso" => toEuclidean (E := Euc 4)
local notation "μ" => riemannianVolumeMeasure I₄ M
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On a four-manifold, a solution of the transposed drift connection equation
whose localized components lie in the first Sobolev space has a global smooth
representative. This is interior regularity and assumes no curvature bounds. -/
theorem smooth_distributional_connection_solution (g : SmoothRiemannianMetric I₄ M)
    (q : C^∞⟮I₄, M; ℝ⟯) (Q : Vec) (V : (x : M) → TangentSpace I₄ x)
    (hV : ∀ W : Vec, Measurable (fun x => g.inner x (V x) (W x)))
    (heq : ∀ W : Vec, HasCompactSupport W →
      (∫ x, Real.exp (-q x) * g.inner x (V x) (weightedVectorLaplacian g q W x) ∂μ g) =
        ∫ x, Real.exp (-q x) * g.inner x (Q x) (W x) ∂μ g)
    (hSob : ∀ (p : M) (Ω : Set V₄), IsOpen Ω → IsCompact (closure Ω) →
      closure Ω ⊆ componentChartTarget p → ∀ (χ : C^∞⟮I₄, M; ℝ⟯),
      HasCompactSupport χ → (∀ z ∈ Ω, χ (componentChartInverse p z) = 1) →
      ∀ (X : ι → D), (∀ z ∈ Ω, ∀ i, (X i).val (componentChartInverse p z) =
        chartBasisVecFiber (I := I₄) p i (componentChartInverse p z)) → ∀ Y : D,
        MemW1p 2 (fun z => let x := componentChartInverse p z
          g.inner x (V x) (Y.val x)) Ω) :
    ∃ S : Vec, ∀ᵐ x ∂μ g, S x = V x := by
  apply smooth_representative_of_local (g := g) V
  intro p
  obtain ⟨r, χ, X, Y, hr, hχ, hpatch⟩ := exists_component_frame_patch g p
  let c := iso ((extChartAt I₄ p) p)
  let Ω := Metric.ball c r
  let Ω' := Metric.ball c (r/2)
  let Γ := componentChartTarget p
  have hK : closure Ω = Metric.closedBall c r := closure_ball c hr.ne'
  have hKc : IsCompact (closure Ω) := hK ▸ isCompact_closedBall c r
  have hsub : closure Ω ⊆ Γ := fun z hz => (hpatch z (hK ▸ hz)).1
  have hΩΓ := subset_closure.trans hsub
  have hZ (z) (hz : z ∈ Ω) := hpatch z (Metric.ball_subset_closedBall hz)
  let Xv := fun i => (X i).val
  let Yv := fun i => (Y i).val
  let Z := fun t => chartTestFrame q (Yv t)
  let A₀ := fun (z : V₄) i j => weightedInvGramOnEuclid g p i j z
  let B := fun t s j => chartFirstCoeff g q p Xv (Z t) (Yv s) j
  let C := fun t s => chartZerothCoeff g q p (Z t) (Yv s)
  let H := fun t => chartSourceCoeff g q p Q (Z t)
  let u := fun i z => let x := componentChartInverse p z
    g.inner x (V x) (Yv i x)
  let hu := fun t => MemW1p.someWitness
    (hSob p Ω Metric.isOpen_ball hKc hsub χ hχ (fun z hz => (hZ z hz).2.1)
      X (fun z hz => (hZ z hz).2.2.1) (Y t))
  obtain ⟨A, m, hm, hAs⟩ := exists_normalizedEllipticCoeff_eq_smul_weightedInvGramOnEuclid
    g p hr hsub
  have hK' : closure Ω' = Metric.closedBall c (r/2) := closure_ball c (half_pos hr).ne'
  have hΩ' : closure Ω' ⊆ Ω := hK' ▸ Metric.closedBall_subset_ball (half_lt_self hr)
  obtain ⟨w, hw⟩ := smooth_components_of_adjoint (chartTargetEuclid_isOpen (I := I₄) p)
    Metric.isOpen_ball hKc hsub Metric.isOpen_ball (hK' ▸ isCompact_closedBall c _) hΩ'
    A₀ (weightedInvGramOnEuclid_contDiffOn g p) (fun z hz => weightedInvGramOnEuclid_posDef g p
      (hΩΓ hz)) A.val hm hAs (u := u) hu H B C
    (fun t => chartSourceCoeff_contDiffOn g q p Q (Z t))
    (fun t i j => chartFirstCoeff_contDiffOn g q p Xv (Z t) (Yv i) j)
    (fun t i => chartZerothCoeff_contDiffOn g q p (Z t) (Yv i))
    (fun t _ hψ hc hs => distributional_component_equation g q Q V hV heq p Metric.isOpen_ball hΩΓ
      Xv Yv (fun z hz => (hZ z hz).2.2.1) (fun z hz => (hZ z hz).2.2.2) t hψ hc hs)
  have hΩ'Ω := subset_closure.trans hΩ'
  exact local_smooth_field_of_components g p V Yv Metric.isOpen_ball
    (Metric.mem_ball_self (half_pos hr)) (hΩ'Ω.trans hΩΓ)
    (fun z hz => (hZ z (hΩ'Ω hz)).2.2.2) w hw

end BryantBlueprint
