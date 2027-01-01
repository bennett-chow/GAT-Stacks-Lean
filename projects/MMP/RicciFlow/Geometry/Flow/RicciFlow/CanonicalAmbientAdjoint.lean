/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeWeightedAdjointPDE
import RicciFlow.Geometry.Manifold.SmoothTangentGluing
import DifferentialGeometry.Geometry.Connection.Laplacian.VectorBundleTrace
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import DifferentialGeometry.Geometry.Operator.Pullback
import DifferentialGeometry.Geometry.VectorField.OpenExtension

/-! # One smooth weighted adjoint on the ambient regular manifold -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Restriction of the actual rough connection Laplacian to an open submanifold. -/
def tangentLaplacianRestrictionContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (U : TopologicalSpace.Opens M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : U),
    rawBundleConnLap (g.restrictOpen U) (LeviCivita (g.restrictOpen U))
      (fun y : U => X (y : M)) x = rawBundleConnLap g (LeviCivita g) X (x : M)

/-- The original index of relatively compact open carriers. -/
abbrev AdjointCarrier (M : Type*) [TopologicalSpace M] :=
  {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}

/-- One density agreeing with every prescribed field, with the ambient PDE and unit bound. -/
def ambientAdjointRealization (g : ℝ → SmoothRiemannianMetric I M)
    (ρ : ℝ → M → ℝ) (c T : ℝ)
    (Y : ∀ V : AdjointCarrier M, ℝ → ∀ x : V.val, TangentSpace I x) : Prop :=
  ∃ W : ℝ → ∀ x : M, TangentSpace I x,
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, W p.1 p.2⟩ : TangentBundle I M))
      (Ioo (0 : ℝ) T ×ˢ univ) ∧
    (∀ V : AdjointCarrier M, ∀ r ∈ Ioo (0 : ℝ) T, ∀ x : V.val, W r x = Y V r x) ∧
    nativeWeightedAdjointFieldContract g ρ c T W ∧
    ∀ r ∈ Ioo (0 : ℝ) T, ∀ x : M,
      let X := (ρ r x)⁻¹ • W r x
      (g r).inner x X X ≤ 1

/-- Transfer compatible local full-row solutions to the original manifold. -/
def canonicalAmbientAdjointContract (g : ℝ → SmoothRiemannianMetric I M) (ρ : ℝ → M → ℝ)
    (c T : ℝ) : Prop :=
  (∀ r ∈ Ioo (0 : ℝ) T, ContMDiff I 𝓘(ℝ) ∞ (ρ r)) →
  (∀ r ∈ Ioo (0 : ℝ) T, ∀ x, 0 < ρ r x) →
  ∀ Y : ∀ V : AdjointCarrier M, ℝ → ∀ x : V.val, TangentSpace I x,
    (∀ V : AdjointCarrier M, ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × V.val => (⟨p.2, Y V p.1 p.2⟩ : TangentBundle I V.val))
      (Ioo (0 : ℝ) T ×ˢ univ)) →
    (∀ U V : AdjointCarrier M, ∀ r ∈ Ioo (0 : ℝ) T,
      ∀ (x : M) (hu : x ∈ U.val) (hv : x ∈ V.val), Y U r ⟨x, hu⟩ = Y V r ⟨x, hv⟩) →
    (∀ V : AdjointCarrier M, nativeWeightedAdjointFieldContract
      (fun r => (g r).restrictOpen V.val) (fun r (x : V.val) => ρ r x) c T (Y V)) →
    (∀ V : AdjointCarrier M, ∀ r ∈ Ioo (0 : ℝ) T, ∀ x : V.val,
      let X := (ρ r x)⁻¹ • Y V r x
      ((g r).restrictOpen V.val).inner x X X ≤ 1) →
    ambientAdjointRealization g ρ c T Y

omit [I.Boundaryless] [T2Space M] in
private lemma restrict_smooth (U : TopologicalSpace.Opens M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun y : U =>
      (⟨y, X (y : M)⟩ : TangentBundle I U)) := by
  simpa only [restrictOpenTangentField_apply] using! contMDiff_restrictOpen_section U X

omit [I.Boundaryless] in
private lemma restrict_cov (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : U) (v : TangentSpace I x) :
    LeviCivita (g.restrictOpen U) (fun y : U => X (y : M)) x v =
      LeviCivita g (fun y => X y) (x : M) v := by
  have he : restrictOpenTangentField U (fun y => X y) = (fun y : U => X (y : M)) :=
    funext (restrictOpenTangentField_apply U _)
  have h := metricCov_restrictOpen_globalSection g U X x v
  rw [he] at h
  exact h

omit [I.Boundaryless] in
private lemma restrict_cov_second (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (X Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : U) :
    let d := LeviCivita (g.restrictOpen U)
    let D := LeviCivita g
    d (fun y : U => d (fun z : U => X (z : M)) y (Z (y : M))) x (Z (x : M)) -
        d (fun y : U => X (y : M)) x (d (fun y : U => Z (y : M)) x (Z (x : M))) =
      D (covApply D (fun y => Z y) (fun y => X y)) (x : M) (Z (x : M)) -
        D (fun y => X y) (x : M) (D (fun y => Z y) (x : M) (Z (x : M))) := by
  intro d D
  let : ContMDiffCovariantDerivative D ∞ :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivative g
  let R : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨covApply D Z X, contMDiffOn_univ.mp
      (covApply_contMDiffOn (cov := D) Z.contMDiff (by simpa using X.contMDiff))⟩
  have hr : (fun y : U => d (fun z : U => X (z : M)) y (Z (y : M))) =
      (fun y : U => R (y : M)) := funext fun y => restrict_cov g U X y (Z (y : M))
  rw [hr]
  refine congrArg₂ (fun a b : TangentSpace I x => a - b) (restrict_cov g U R x (Z (x : M))) ?_
  refine (restrict_cov g U X x _).trans ?_
  exact congrArg (fun v : TangentSpace I x => D X (x : M) v)
    (restrict_cov g U Z x (Z (x : M)))

omit [I.Boundaryless] in
/-- Take the same orthonormal frame in the ambient and restricted trace. -/
theorem tangent_laplacian_restriction (g : SmoothRiemannianMetric I M) :
    tangentLaplacianRestrictionContract g := by
  intro U X x
  let Z : Fin (Module.finrank ℝ E) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    fun i => ⟨smoothOrthoFrame g (x : M) i, by
      let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
      exact smoothOrthoFrame_smooth g (x : M) i⟩
  let e : Fin (Module.finrank ℝ E) → ∀ y : U, TangentSpace I y :=
    fun i y => Z i (y : M)
  have ho (i j) : (g.restrictOpen U).inner x (e i x) (e j x) = if i = j then 1 else 0 :=
    by
      let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
      exact smoothOrthoFrame_orthonormal_at_center g (x : M) i j
  let fb : FiberBundle E (TangentSpace I : U → Type _) :=
    TangentSpace.fiberBundle (I := I) (M := U)
  let vb : VectorBundle ℝ E (TangentSpace I : U → Type _) :=
    TangentSpace.vectorBundle (I := I) (M := U)
  let cvb : ContMDiffVectorBundle ∞ E (TangentSpace I : U → Type _) I := by
    have : IsManifold I (∞ + 1) U := inferInstanceAs (IsManifold I ∞ U)
    exact TangentBundle.contMDiffVectorBundle (I := I) (M := U)
  have h := @rawBundleConnLap_eq_sum_covariantDerivative_of_orthonormal_of_contMDiffAt
    E _ _ _ H _ I U _ _ _ _ E _ _ (TangentSpace I : U → Type _) _ _ _ fb vb _ cvb
    (g.restrictOpen U) (LeviCivita (g.restrictOpen U))
    (leviCivitaConnectionOfMetric_contMDiffCovariantDerivative _)
    (fun y : U => X (y : M)) x ((restrict_smooth U X x).of_le (by simp))
    e ho (fun i => (restrict_smooth U (Z i) x).mdifferentiableAt (by simp))
  refine h.trans ?_
  rw [rawBundleConnLap_def]
  exact Finset.sum_congr rfl (fun i _ => restrict_cov_second g U X (Z i) x)

omit [I.Boundaryless] in
private lemma carrier_at (I : ModelWithCorners ℝ E H) (x : M) :
    ∃ V : AdjointCarrier M, x ∈ V.val := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨U, hu, hx, _, hc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := x)) isOpen_univ (subset_univ _)
  exact ⟨⟨⟨U, hu⟩, hc⟩, hx (mem_singleton x)⟩

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E] in
private lemma ambient_smooth_at (U : TopologicalSpace.Opens M) {T : ℝ}
    (X : ℝ → ∀ x : M, TangentSpace I x) (Y : ℝ → ∀ x : U, TangentSpace I x)
    (hY : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × U => (⟨p.2, Y p.1 p.2⟩ : TangentBundle I U))
      (Ioo (0 : ℝ) T ×ˢ univ))
    (he : ∀ r ∈ Ioo (0 : ℝ) T, ∀ x : U, X r x = Y r x)
    (p : ℝ × M) (ht : p.1 ∈ Ioo (0 : ℝ) T) (hx : p.2 ∈ U) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun z : ℝ × M => (⟨z.2, X z.1 z.2⟩ : TangentBundle I M)) p := by
  classical
  let j : ℝ × M → U := fun z => if h : z.2 ∈ U then ⟨z.2, h⟩ else ⟨p.2, hx⟩
  have hj : ∀ᶠ z in 𝓝 p, (j z : M) = z.2 := by
    filter_upwards [continuous_snd.continuousAt (U.isOpen.mem_nhds hx)] with z hz
    change z.2 ∈ U at hz
    simp only [j, dite_eq_left hz]
  have hd : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ j p := by
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    exact contMDiffAt_snd.congr_of_eventuallyEq hj
  let a := fun z : ℝ × M => (z.1, j z)
  have ha : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ a p :=
    contMDiffAt_fst.prodMk hd
  have hT : ContMDiff I.tangent I.tangent ∞ (tangentMap I I (Subtype.val : U → M)) :=
    (contMDiff_subtype_val (I := I) (n := ∞)).contMDiff_tangentMap (by simp)
  have hh := (hY (a p) ⟨ht, mem_univ _⟩).contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
  apply (hT.contMDiffAt.comp p (hh.comp p ha)).congr_of_eventuallyEq
  filter_upwards [hj, continuous_fst.continuousAt (isOpen_Ioo.mem_nhds ht)] with z hz hr
  change (⟨z.2, X z.1 z.2⟩ : TangentBundle I M) =
    ⟨(j z : M), mfderiv I I (Subtype.val : U → M) (j z) (Y z.1 (j z))⟩
  rw [mfderiv_subtype_val_apply, ← he z.1 hr (j z)]
  exact congrArg (fun y : M => (⟨y, X z.1 y⟩ : TangentBundle I M)) hz.symm

omit [I.Boundaryless] in
private lemma restrict_drift (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : U) (ρ : M → ℝ)
    (hs : ContMDiff I 𝓘(ℝ) ∞ ρ) (hp : 0 < ρ x) :
    LeviCivita (g.restrictOpen U) (fun y : U => X (y : M)) x
      (gradientFun (g.restrictOpen U) (fun y : U => Real.log (ρ y)) x) =
    LeviCivita g X (x : M) (gradientFun g (fun y => Real.log (ρ y)) (x : M)) := by
  have hm : MDifferentiableAt I 𝓘(ℝ) (fun y => Real.log (ρ y)) (x : M) :=
    (Real.differentiableAt_log hp.ne').mdifferentiableAt.comp (x : M)
      ((hs (x : M)).mdifferentiableAt (by simp))
  have hg := gradientFun_restrictOpen g U (fun y => Real.log (ρ y)) x hm
  rw [restrictOpenTangentField_apply] at hg
  exact (restrict_cov g U X x _).trans
    (congrArg (fun v : TangentSpace I x => LeviCivita g X (x : M) v) hg)

private lemma restrict_ricci (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (x : U) (v : TangentSpace I x) :
    ricciSharp (g.restrictOpen U) x v = ricciSharp g (x : M) v := by
  simpa only [mfderiv_subtype_val_apply] using! ricciSharp_restrictOpen g U x v

private lemma ambient_equations (g : ℝ → SmoothRiemannianMetric I M) (ρ : ℝ → M → ℝ)
    (c T : ℝ) (U : TopologicalSpace.Opens M) (Y : ℝ → ∀ x : U, TangentSpace I x)
    (hY : nativeWeightedAdjointFieldContract (fun r => (g r).restrictOpen U)
      (fun r (x : U) => ρ r x) c T Y)
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (he : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y : U, X s y = (ρ s y)⁻¹ • Y s y)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) T) (x : U)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => (⟨y, X r y⟩ : TangentBundle I M)))
    (hs : ContMDiff I 𝓘(ℝ) ∞ (ρ r)) (hp : 0 < ρ r x) :
    let L := rawBundleConnLap (g r) (LeviCivita (g r)) (X r) (x : M)
    let B := (LeviCivita (g r)).toFun (X r) (x : M)
      (gradientFun (g r) (fun y => Real.log (ρ r y)) (x : M))
    let A := ricciSharp (g r) (x : M) (X r x)
    HasDerivAt (fun s => X s x) (L + (2 : ℝ) • B - A) r ∧
    HasDerivAt (fun t => X (c - t) x) (-L - (2 : ℝ) • B + A) (c - r) := by
  intro L B A
  let F : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨X r, hX⟩
  let Z := fun s (y : U) => (ρ s y)⁻¹ • Y s y
  have heq : Z r = (fun y : U => F (y : M)) := (funext (he r hr)).symm
  let d := LeviCivita ((g r).restrictOpen U)
  have hL : rawBundleConnLap ((g r).restrictOpen U) d (Z r) x = L := by
    rw [heq]
    exact tangent_laplacian_restriction (g r) U F x
  have hB : d (Z r) x
      (gradientFun ((g r).restrictOpen U) (fun y : U => Real.log (ρ r y)) x) = B := by
    rw [heq]
    exact restrict_drift (g r) U F x (ρ r) hs hp
  have hA : ricciSharp ((g r).restrictOpen U) x (Z r x) = A := by
    rw [heq]
    exact restrict_ricci (g r) U x (X r x)
  have hl := (hY.2.2 r hr x).2
  rw [← hL, ← hB, ← hA]
  constructor
  · apply hl.1.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s h
    exact he s h x
  · apply hl.2.congr_of_eventuallyEq
    have hc : ContinuousAt (fun t : ℝ => c - t) (c - r) :=
      continuousAt_const.sub continuousAt_id
    filter_upwards [hc (isOpen_Ioo.mem_nhds (by simpa using hr))] with t h
    exact he (c - t) h x

/-- Glue the densities and transfer the actual moving equations and physical bound. -/
theorem canonical_ambient_adjoint (g : ℝ → SmoothRiemannianMetric I M) (ρ : ℝ → M → ℝ)
    (c T : ℝ) : canonicalAmbientAdjointContract g ρ c T := by
  classical
  intro hs hp Y hY hover hlocal hbound
  let V := fun x : M => (carrier_at I x).choose
  have hv (x : M) : x ∈ (V x).val := (carrier_at I x).choose_spec
  let W : ℝ → ∀ x : M, TangentSpace I x := fun r x => Y (V x) r ⟨x, hv x⟩
  have he (U : AdjointCarrier M) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) T) (x : U.val) :
      W r x = Y U r x :=
    hover (V x) U r hr (x : M) (hv x) x.property
  let X := fun r (x : M) => (ρ r x)⁻¹ • W r x
  have hx (U : AdjointCarrier M) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) T) (x : U.val) :
      X r x = (ρ r x)⁻¹ • Y U r x := by
    exact congrArg (fun v : TangentSpace I x => (ρ r x)⁻¹ • v) (he U r hr x)
  have hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))
      (Ioo (0 : ℝ) T ×ˢ univ) := by
    intro p h
    let U := V p.2
    exact (ambient_smooth_at U.val X (fun r y => (ρ r y)⁻¹ • Y U r y)
      (hlocal U).1 (hx U) p h.1 (hv p.2)).contMDiffWithinAt
  refine ⟨W, ?_, he, ⟨hX, Geometry.smooth_tangent_time_sections _ isOpen_Ioo X hX, ?_⟩, ?_⟩
  · intro p h
    let U := V p.2
    exact (ambient_smooth_at U.val W (Y U) (hY U) (he U) p h.1 (hv p.2)).contMDiffWithinAt
  · intro r hr x
    have hslice : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun y : M => (⟨y, X r y⟩ : TangentBundle I M)) :=
      contMDiffOn_univ.mp (hX.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun y _ => ⟨hr, mem_univ y⟩))
    refine ⟨smul_inv_smul₀ (hp r hr x).ne' (W r x), ?_⟩
    exact ambient_equations g ρ c T (V x).val (Y (V x)) (hlocal (V x))
      X (hx (V x)) r hr ⟨x, hv x⟩ hslice (hs r hr) (hp r hr x)
  · intro r hr x
    exact hbound (V x) r hr ⟨x, hv x⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
