/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming scalar equation.
The chart selection uses Peng Lu's projective minor argument in #2176.
-/
import KltFrameMetric
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltframe

/-! # The fixed adapted measure before the choice of a scalar solution

Every nonsingular tuple of regular functions and every Cartier chart
through the point give the same positive density relative to n! times
the volume of an arbitrary smooth reference metric.
-/

noncomputable section

open Set Filter Manifold ComplexManifold CategoryTheory AlgebraicGeometry
open HomogeneousLocalization DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

open private frame_value from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltframe
open private minor_at from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltminors

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

variable {X : Scheme.{0}} {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

/-- One nonsingular algebraic coordinate tuple at v in the given manifold. -/
structure KltChart (r : V → (Sℂ ⟶ X)) (E : Module.Basis Iₙ ℂ F) (v : V) where
  patch : X.Opens
  mem : r v (IsLocalRing.closedPoint ℂ) ∈ patch
  sections : Iₙ → Γ(X, patch)
  ψ : V → Iₙ → ℂ
  germ : ∀ᶠ v' in 𝓝 v, ∃ hv : r v' (IsLocalRing.closedPoint ℂ) ∈ patch, ∀ l,
    ψ v' l = nativeDiscPointEvaluation (r v')
      (X.presheaf.germ patch (r v' (IsLocalRing.closedPoint ℂ)) hv (sections l))
  nonsingular : ((Pi.basisFun ℂ Iₙ).det.compLinearMap
    (mfderiv IC 𝓘(ℂ, Iₙ → ℂ) ψ v : F →L[ℂ] (Iₙ → ℂ)).toLinearMap) E ≠ 0

variable [IsManifold 𝓘(ℂ, F) ∞ V]

/-- Extract a tuple from the immersion clause for the actual projective coordinates. -/
theorem klt_chart {n : ℕ} (i : X ⟶ Proj (gradeℂ n)) (r : V → (Sℂ ⟶ X))
    (hc : nativeDiscPointCompatible n i F r) (E : Module.Basis Iₙ ℂ F) (v : V) :
    Nonempty (KltChart r E v) := by
  let z := fun y => r y (IsLocalRing.closedPoint ℂ)
  let ev := fun y => nativeDiscPointEvaluation (r y)
  let Y : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hY : ∀ k, Y k ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  obtain ⟨b, hb, hi⟩ := hc.2.1 v
  let W := Proj.basicOpen (gradeℂ n) (Y b)
  let s := fun l => i.app W (Proj.awayToSection (gradeℂ n) (Y b)
    (Away.isLocalizationElem (hY b) (hY l)))
  let Z := fun y l => nativeDiscPatchEval (gradeℂ n) i z ev (Y b)
    (Away.isLocalizationElem (hY b) (hY l)) y
  have he (l) (y : V) (hy : z y ∈ i ⁻¹ᵁ W) :
      Z y l = ev y (X.presheaf.germ (i ⁻¹ᵁ W) (z y) hy (s l)) := by
    change i (z y) ∈ Proj.basicOpen (gradeℂ n) (Y b) at hy
    exact dite_eq_left hy
  have h : z v ∈ i ⁻¹ᵁ W := by
    have h₀ : z ((chartAt F v).symm (chartAt F v v)) ∈ i ⁻¹ᵁ W := hb.1.self_of_nhds
    rwa [(chartAt F v).left_inv (mem_chart_source F v)] at h₀
  have hm : ContMDiffAt IC 𝓘(ℂ, Fin (n + 1) → ℂ) ∞ Z v :=
    contMDiffAt_pi_space.mpr fun l => hc.1.2 _ v h (s l) (fun y => Z y l)
      (Eventually.of_forall (he l))
  obtain ⟨k, hk⟩ := minor_at E v Z hm hi
  refine ⟨⟨i ⁻¹ᵁ W, h, s ∘ k, fun y l => Z y (k l), ?_, hk⟩⟩
  filter_upwards [hc.1.1.1.continuousAt.eventually ((i ⁻¹ᵁ W).isOpen.eventually_mem h)]
    with y hy
  exact ⟨hy, fun l => he (k l) y hy⟩

variable [IsIntegral X]

/-- The logarithmic scalar equation uses R relative to n! times the volume of h.
Require both existence and agreement of chart expressions, before any time is chosen. -/
def IsKltRatio [Algebra ℂ X.functionField] (r : V → (Sℂ ⟶ X))
    (Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField))
    (E : Module.Basis Iₙ ℂ F) (ℓ : ℕ) (U : X → X.Opens) (d : X → X.functionField)
    (S : X → (Sℂ ⟶ X) → ℝ) (C : ℝ) (h : SmoothRiemannianMetric II V) (R : V → ℝ) :
    Prop :=
  ∀ v, 0 < R v ∧ Nonempty (KltChart r E v) ∧
    ∀ (c : KltChart r E v) (j : X), r v (IsLocalRing.closedPoint ℂ) ∈ U j →
      let x := r v (IsLocalRing.closedPoint ℂ)
      let A := X.presheaf.stalk x
      let t := fun l => algebraMap A X.functionField
        (X.presheaf.germ c.patch x c.mem (c.sections l))
      let Δ := Q.det fun l => KaehlerDifferential.D ℂ X.functionField (t l)
      let Jd := ((Pi.basisFun ℂ Iₙ).det.compLinearMap
        (mfderiv IC 𝓘(ℂ, Iₙ → ℂ) c.ψ v : F →L[ℂ] (Iₙ → ℂ)).toLinearMap) E
      (∃ u : A, IsUnit u ∧ algebraMap A X.functionField u = Δ⁻¹ ^ ℓ / d j) ∧
      ∀ u : A, algebraMap A X.functionField u = Δ⁻¹ ^ ℓ / d j →
        C * (‖nativeDiscPointEvaluation (r v) u * Jd ^ ℓ‖ ^ 2 / S j (r v)) ^ (1 / (ℓ : ℝ)) =
          R v * kltCoefficient E h v

variable [IsLocallyNoetherian X]

/-- The codimension-one coefficient on X determines every local unit needed
for the adapted volume. The fixed multiplier is independent of the flow. -/
theorem klt_ratio {n : ℕ} (i : X ⟶ Proj (gradeℂ n)) (s : X ⟶ Sℂ) [IsProper s]
    (hnorm : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (r : V → (Sℂ ⟶ X)) (hr : ∀ v, r v ≫ s = 𝟙 _)
    (hreg : ∀ v, IsRegularLocalRing (X.presheaf.stalk (r v (IsLocalRing.closedPoint ℂ))))
    (hdim : nativeDiscPointHeight s (Module.finrank ℂ F))
    (hc : nativeDiscPointCompatible n i F r) (hjet : nativeDiscPointStalkJets s F r)
    (E : Module.Basis Iₙ ℂ F) (ℓ : ℕ) (U : X → X.Opens) (d : X → X.functionField)
    (S : X → (Sℂ ⟶ X) → ℝ) {C : ℝ} (hC : 0 < C) (h : SmoothRiemannianMetric II V)
    (hd : ∀ j, j ∈ U j ∧ d j ≠ 0)
    (ht : ∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x)
    (hS : ∀ v, 0 < S (r v (IsLocalRing.closedPoint ℂ)) (r v)) :
    let z := fun v => r v (IsLocalRing.closedPoint ℂ)
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars s)).toAlgebra
    ∀ Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField),
    (∀ j v, z v ∈ U j → ∃ a : X.presheaf.stalk (z v), IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk (z v)) X.functionField a * d (z v) ∧
      S (z v) (r v) = ‖nativeDiscPointEvaluation (r v) a‖ ^ 2 * S j (r v)) →
    (∀ x : X, Order.coheight x = 1 →
      let A := X.presheaf.stalk x
      let Δ := fun u : Iₙ → A => Q.det fun l => KaehlerDifferential.D ℂ X.functionField
        (algebraMap A X.functionField (u l))
      ∃ g : X.functionField, g ≠ 0 ∧
        Submodule.span A (Set.range Δ) = Submodule.span A {g} ∧
        (ℓ : ℝ) * Scheme.ord g⁻¹ x = (Scheme.ord (d x) x : ℝ)) →
    ∃ R, IsKltRatio r Q E ℓ U d S C h R := by
  intro z Q hu hX
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars s)).toAlgebra
  choose L hL using frame_value s hnorm r hr hreg hdim hjet ℓ U d S hd ht Q E hu hX
  let R := fun v => C * (L v) ^ (1 / (ℓ : ℝ)) / kltCoefficient E h v
  refine ⟨R, ?_⟩
  intro v
  obtain ⟨c⟩ := klt_chart i r hc E v
  have hv : 0 < L v := by
    obtain ⟨⟨u, hunit, he⟩, hval⟩ :=
      hL v c.patch c.mem c.sections c.ψ c.germ c.nonsingular (z v) (hd _).1
    rw [← hval u he]
    have hne := (hunit.map (nativeDiscPointEvaluation (r v))).ne_zero
    exact div_pos (pow_pos (norm_pos_iff.mpr
      (mul_ne_zero hne (pow_ne_zero ℓ c.nonsingular))) _) (hS v)
  refine ⟨div_pos (mul_pos hC (Real.rpow_pos_of_pos hv _)) (klt_coefficient_pos E h v),
    ⟨c⟩, ?_⟩
  intro b j hj
  obtain ⟨hex, hval⟩ := hL v b.patch b.mem b.sections b.ψ b.germ b.nonsingular j hj
  refine ⟨hex, ?_⟩
  intro u he
  unfold R
  erw [hval u he, div_mul_cancel₀ _ (klt_coefficient_pos E h v).ne']

end MMPCheck
end
