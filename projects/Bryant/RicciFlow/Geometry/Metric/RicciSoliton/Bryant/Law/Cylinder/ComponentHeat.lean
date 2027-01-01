/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CylinderCovariant
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CylinderReaction
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.WeightedTensorTrace

/-! # Equations of the translation-invariant blocks on the round shrinking cylinder

We test the Lichnerowicz equation in fixed tangent vectors, using an orthonormal
basis for the metric at the time of evaluation. Thus time differentiation never
differentiates a moving basis. The three kinds of slots then give Law's component
equations, following Brendle's cylinder calculation.
-/

noncomputable section
open Set Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open BryantBlueprint
namespace BryantLaw
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
local notation "I₃" => 𝓡 3
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "Cyl" => RoundLink × ℝ
local notation "g₃" => roundLinkMetric
local notation "LField" => Tensor0SField (I := I₃) (M := RoundLink) (n := ∞)
local notation "PField" => Tensor0SField (I := P) (M := RoundLink × ℝ) (n := ∞)

/-- The full symmetric Lichnerowicz heat equation on the round shrinking
cylinder. At each evaluation time it is tested in every fixed orthonormal basis
of the whole four-dimensional tangent space. -/
structure SolvesShrinkingCylinderLichnerowicz (A : ℝ → PField 2) (s T : ℝ) : Prop where
  symmetric : ∀ t ∈ Icc s T, ∀ x v w, A t x (vec2 (I := P) v w) = A t x (vec2 (I := P) w v)
  equation : ∀ t ∈ Ioc s T, ∀ ht : t < 1,
    let g := cylinderMetric (scaleMetric (4 * (1 - t)) (mul_pos (by norm_num) (sub_pos.mpr ht)) g₃)
    ∀ (x : Cyl) (ι : Type) [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace P x)),
    (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) → ∀ i j,
    HasDerivWithinAt (fun q => A q x (vec2 (I := P) (b i) (b j)))
      (weightedRoughLaplacian0S g 0 (A t) x (vec2 (I := P) (b i) (b j)) +
        lichnerowiczReaction g b (A t x) i j) (Icc s T) t

/-- A horizontal-horizontal block uses both inputs in their given order. -/
def horizontalSlots : Fin 2 → Option (Fin 2) := some

/-- The mixed block inserts the link vector first and the cylinder axis second. -/
def mixedSlots : Fin 2 → Option (Fin 1) := ![some 0, none]

/-- The axial block inserts the cylinder axis in both entries. -/
def axialSlots : Fin 2 → Option (Fin 0) := fun _ => none

private theorem slots_horizontal (x : Cyl) (u v : TangentSpace I₃ x.1) :
    cylinderSlots x horizontalSlots (vec2 (I := I₃) u v) = vec2 (I := P) (u, 0) (v, 0) := by
  funext j
  fin_cases j <;> rfl

private theorem slots_mixed (x : Cyl) (v : TangentSpace I₃ x.1) :
    cylinderSlots x mixedSlots (fun _ => v) = vec2 (I := P) (v, 0) (0, 1) := by
  funext j
  fin_cases j <;> rfl

private theorem slots_axial (x : Cyl) (v : Fin 0 → TangentSpace I₃ x.1) :
    cylinderSlots x axialSlots v = vec2 (I := P) (0, 1) (0, 1) := by
  funext j
  fin_cases j <;> rfl

/-- Horizontal block evaluation on two lifted vectors. -/
theorem IsCylinderComponent.horizontal_eval {A : PField 2} {H : LField 2}
    (h : IsCylinderComponent A H horizontalSlots) (x : RoundLink) (z : ℝ)
    (v w : TangentSpace I₃ x) :
    A (x,z) (vec2 (I := P) (v,0) (w,0)) = H x (vec2 (I := I₃) v w) := by
  simpa only [slots_horizontal] using h (x,z) (vec2 (I := I₃) v w)

/-- Mixed block evaluation with the axis in the second slot. -/
theorem IsCylinderComponent.mixed_eval {A : PField 2} {σ : LField 1}
    (h : IsCylinderComponent A σ mixedSlots) (x : RoundLink) (z : ℝ) (v : TangentSpace I₃ x) :
    A (x,z) (vec2 (I := P) (v,0) (0,1)) = σ x (fun _ => v) := by
  simpa only [slots_mixed] using h (x,z) (fun _ => v)

/-- Axial block evaluation with both slots equal to the cylinder axis. -/
theorem IsCylinderComponent.axial_eval {A : PField 2} {χ : LField 0}
    (h : IsCylinderComponent A χ axialSlots) (x : RoundLink) (z : ℝ) :
    A (x,z) (vec2 (I := P) (0,1) (0,1)) = χ x Fin.elim0 := by
  simpa only [slots_axial] using h (x,z) Fin.elim0

private theorem hasDerivWithinAt_of_tensor_basis {k : ℕ} {x : RoundLink}
    {ι : Type} [Finite ι] (b : Module.Basis ι ℝ (TangentSpace I₃ x))
    {A : ℝ → Tensor0SSpace k I₃ x} {D : Tensor0SSpace k I₃ x} {J : Set ℝ} {r : ℝ}
    (h : ∀ e : Fin k → ι, HasDerivWithinAt (fun t => A t (fun j => b (e j)))
      (D (fun j => b (e j))) J r) (v : Fin k → TangentSpace I₃ x) :
    HasDerivWithinAt (fun t => A t v) (D v) J r := by
  classical
  let := Fintype.ofFinite ι
  have hexp (U : Tensor0SSpace k I₃ x) : U v = ∑ e : Fin k → ι,
      (∏ j, b.repr (v j) (e j)) * U (fun j => b (e j)) := by
    calc U v = U (fun j => ∑ i, b.repr (v j) i • b i) := by
           congr 1
           funext j
           exact (b.sum_repr (v j)).symm
         _ = ∑ e : Fin k → ι, U (fun j => b.repr (v j) (e j) • b (e j)) :=
           U.map_sum (fun j i => b.repr (v j) i • b i)
         _ = _ := by
           apply Finset.sum_congr rfl
           intro e _
           rw [U.map_smul_univ, smul_eq_mul]
  simp_rw [hexp]
  exact HasDerivWithinAt.fun_sum (fun e _ => (h e).const_mul _)


private theorem cylinder_component_derivative {s T t : ℝ} (ht : t ∈ Ioc s T) (ht' : t < 1)
    {A : ℝ → PField 2} (sol : SolvesShrinkingCylinderLichnerowicz A s T)
    {k : ℕ} {Q : ℝ → LField k} {p : Fin 2 → Option (Fin k)}
    (comp : ∀ r ∈ Icc s T, IsCylinderComponent (A r) (Q r) p)
    (x : RoundLink) (z : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I₃ x))
    (hb : ∀ i j, (scaleMetric (4 * (1 - t)) (mul_pos (by norm_num) (sub_pos.mpr ht')) g₃).inner
      x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin k → TangentSpace I₃ x) (i j : ι ⊕ Unit)
    (hv : cylinderSlots (x, z) p v = vec2 (I := P) (cylinderFrame b z i) (cylinderFrame b z j))
    {R : ℝ} (hR : lichnerowiczReaction (cylinderMetric (scaleMetric (4 * (1 - t))
      (mul_pos (by norm_num) (sub_pos.mpr ht')) g₃)) (cylinderFrame b z) (A t (x, z)) i j = R) :
    HasDerivWithinAt (fun r => Q r x v)
      ((4 * (1 - t))⁻¹ * weightedRoughLaplacian0S g₃ 0 (Q t) x v + R) (Icc s T) t := by
  let G := scaleMetric (4 * (1 - t)) (mul_pos (by norm_num) (sub_pos.mpr ht')) g₃
  have ht₀ : t ∈ Icc s T := ⟨ht.1.le, ht.2⟩
  have h := sol.equation t ht ht' (x,z) (ι ⊕ Unit) (cylinderFrame b z)
    (orthonormal_cylinderFrame G b hb z) i j
  rw [hR, ← hv, (comp t ht₀).rough_laplacian, rough_laplacian_scaled_link] at h
  exact h.congr_of_mem (fun q hq => (comp q hq (x,z) v).symm) ht₀

/-- The mixed block of any symmetric translation-invariant solution evolves by
rough heat with damping two, in logarithmic heat time. -/
theorem SolvesShrinkingCylinderLichnerowicz.mixed_heat {s T : ℝ} (hT : T < 1)
    {A : ℝ → PField 2} (sol : SolvesShrinkingCylinderLichnerowicz A s T) {σ : ℝ → LField 1}
    (comp : ∀ r ∈ Icc s T, IsCylinderComponent (A r) (σ r) mixedSlots) :
    SolvesDampedTensorHeat g₃ σ 2 s T (fun t => (4 * (1 - t))⁻¹) := by
  classical
  intro t ht x v
  have ht' := lt_of_le_of_lt ht.2 hT
  have ht₀ : t ∈ Icc s T := ⟨ht.1.le, ht.2⟩
  let a := 4 * (1 - t)
  have ha : 0 < a := mul_pos (by norm_num) (sub_pos.mpr ht')
  let G := scaleMetric a ha g₃
  obtain ⟨b, hb⟩ := Tensor0SBundle.exists_orthonormal_basis G x
  let B := cylinderFrame b 0
  apply hasDerivWithinAt_of_tensor_basis b (v := v)
  intro e
  let i := e 0
  have he : (fun j => b (e j)) = (fun _ => b i) := by
    funext j
    exact congrArg b (congrArg e (Subsingleton.elim j 0))
  rw [he]
  have hv : cylinderSlots (x, (0:ℝ)) mixedSlots (fun _ => b i) =
      vec2 (I := P) (B (.inl i)) (B (.inr ())) := by
    rw [slots_mixed, show B (.inl i) = _ from cylinderFrame_inl ..,
      show B (.inr ()) = _ from cylinderFrame_inr ..]
    rfl
  have hR := (shrinking_cylinder_reaction ha x 0 b hb (A t (x,0))
    (sol.symmetric t ht₀ (x,0))).2.1 i
  have hq := cylinder_component_derivative ht ht' sol comp x 0 b hb _ _ _ hv hR
  have hval : A t (x,0) (vec2 (I := P) (B (.inl i)) (B (.inr ()))) = σ t x (fun _ => b i) :=
    hv ▸ comp t ht₀ (x,0) _
  apply hq.congr_deriv
  change _ + -(2 * a⁻¹) * (A t (x,0) _) = a⁻¹ * (_ - 2 * _)
  rw [hval]
  change a⁻¹ * weightedRoughLaplacian0S g₃ 0 (σ t) x (fun _ => b i) +
      -(2 * a⁻¹) * σ t x (fun _ => b i) =
    a⁻¹ * (weightedRoughLaplacian0S g₃ 0 (σ t) x (fun _ => b i) - 2 * σ t x (fun _ => b i))
  ring

/-- The axial-axial block is an undamped rank-zero heat solution on the link. -/
theorem SolvesShrinkingCylinderLichnerowicz.axial_heat {s T : ℝ} (hT : T < 1)
    {A : ℝ → PField 2} (sol : SolvesShrinkingCylinderLichnerowicz A s T) {χ : ℝ → LField 0}
    (comp : ∀ r ∈ Icc s T, IsCylinderComponent (A r) (χ r) axialSlots) :
    SolvesDampedTensorHeat g₃ χ 0 s T (fun t => (4 * (1 - t))⁻¹) := by
  classical
  intro t ht x v
  have ht' := lt_of_le_of_lt ht.2 hT
  have ht₀ : t ∈ Icc s T := ⟨ht.1.le, ht.2⟩
  let a := 4 * (1 - t)
  have ha : 0 < a := mul_pos (by norm_num) (sub_pos.mpr ht')
  let G := scaleMetric a ha g₃
  obtain ⟨b, hb⟩ := Tensor0SBundle.exists_orthonormal_basis G x
  let B := cylinderFrame b 0
  have hv : cylinderSlots (x, (0:ℝ)) axialSlots v =
      vec2 (I := P) (B (.inr ())) (B (.inr ())) := by
    rw [slots_axial, show B (.inr ()) = _ from cylinderFrame_inr ..]
  have hR := (shrinking_cylinder_reaction ha x 0 b hb (A t (x,0))
    (sol.symmetric t ht₀ (x,0))).2.2
  have hq := cylinder_component_derivative ht ht' sol comp x 0 b hb _ _ _ hv hR
  apply hq.congr_deriv
  simp



/-- Contraction in an orthonormal link basis equals the sum of diagonal components. -/
theorem trace_link_basis (G : SmoothRiemannianMetric I₃ RoundLink) {x : RoundLink} {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (TangentSpace I₃ x))
    (hb : ∀ i j, G.inner x (b i) (b j) = if i = j then 1 else 0) (Q : Tensor0SSpace 2 I₃ x) :
    metricTracePair0SAt G Q = ∑ i, Q (vec2 (I := I₃) (b i) (b i)) := by
  rw [metricTracePair0SAt_eq_sum_basis G b _ (metricInverseInBasis_of_orthonormal G b hb)]
  simp [identityInvMetric, diagonalInvMetric]

/-- The horizontal block evolves by the link rough Laplacian plus the round
constant-curvature action on symmetric two-tensors. Both terms are divided by
the horizontal metric scale. -/
theorem SolvesShrinkingCylinderLichnerowicz.horizontal_heat {s T : ℝ} (hT : T < 1)
    {A : ℝ → PField 2} (sol : SolvesShrinkingCylinderLichnerowicz A s T) {H : ℝ → LField 2}
    (comp : ∀ r ∈ Icc s T, IsCylinderComponent (A r) (H r) horizontalSlots)
    (t : ℝ) (ht : t ∈ Ioc s T) (x : RoundLink) (v : Fin 2 → TangentSpace I₃ x) :
    HasDerivWithinAt (fun r => H r x v) (((4 * (1 - t))⁻¹ •
      (weightedRoughLaplacian0S g₃ 0 (H t) x +
        (2 * tensorTrace g₃ (H t) x) • metricTensor0S g₃ x - (6 : ℝ) • H t x)) v) (Icc s T) t := by
  classical
  have ht' := lt_of_le_of_lt ht.2 hT
  have ht₀ : t ∈ Icc s T := ⟨ht.1.le, ht.2⟩
  let a := 4 * (1 - t)
  have ha : 0 < a := mul_pos (by norm_num) (sub_pos.mpr ht')
  let G := scaleMetric a ha g₃
  obtain ⟨b, hb⟩ := Tensor0SBundle.exists_orthonormal_basis G x
  let B := cylinderFrame b 0
  have hv (i j) : cylinderSlots (x, (0:ℝ)) horizontalSlots (vec2 (I := I₃) (b i) (b j)) =
      vec2 (I := P) (B (.inl i)) (B (.inl j)) := by
    rw [slots_horizontal, show B (.inl i) = _ from cylinderFrame_inl ..,
      show B (.inl j) = _ from cylinderFrame_inl ..]
    rfl
  have hval (i j) : A t (x,0) (vec2 (I := P) (B (.inl i)) (B (.inl j))) =
      H t x (vec2 (I := I₃) (b i) (b j)) :=
    hv i j ▸ comp t ht₀ (x,0) _
  have htrace : (∑ i, A t (x,0) (vec2 (I := P) (B (.inl i)) (B (.inl i)))) =
      a⁻¹ * tensorTrace g₃ (H t) x := by
    simp_rw [hval]
    rw [← trace_link_basis G b hb, metricTracePair0SAt_scaleMetric]
    rfl
  apply hasDerivWithinAt_of_tensor_basis b (v := v)
  intro e
  let i := e 0
  let j := e 1
  have he : (fun m => b (e m)) = vec2 (I := I₃) (b i) (b j) := by
    funext m
    fin_cases m <;> rfl
  rw [he]
  have hR := (shrinking_cylinder_reaction ha x 0 b hb (A t (x,0))
    (sol.symmetric t ht₀ (x,0))).1 i j
  have hq := cylinder_component_derivative ht ht' sol comp x 0 b hb _ _ _ (hv i j) hR
  apply hq.congr_deriv
  let w := vec2 (I := I₃) (b i) (b j)
  let L := weightedRoughLaplacian0S g₃ 0 (H t) x w
  let tr := tensorTrace g₃ (H t) x
  change a⁻¹ * L + a⁻¹ * (2 * (if i = j then
      ∑ k, A t (x,0) (vec2 (I := P) (B (.inl k)) (B (.inl k))) else 0) -
      6 * A t (x,0) (vec2 (I := P) (B (.inl i)) (B (.inl j)))) =
    a⁻¹ * (L + (2 * tr) * metricTensor0S g₃ x w - 6 * H t x w)
  rw [htrace, hval, metricTensor0S_apply]
  have hG := hb i j
  change a * roundLinkMetric.inner x (b i) (b j) = _ at hG
  change a⁻¹ * L + a⁻¹ * (2 * (if i = j then a⁻¹ * tr else 0) - 6 * H t x w) =
    a⁻¹ * (L + (2 * tr) * roundLinkMetric.inner x (b i) (b j) - 6 * H t x w)
  by_cases h : i = j
  · simp only [h, ↓reduceIte] at hG ⊢
    field_simp [ha.ne']
    linear_combination -2 * tr * hG
  · simp only [h, ↓reduceIte] at hG ⊢
    rw [(mul_eq_zero.mp hG).resolve_left ha.ne']
    ring


end BryantLaw
