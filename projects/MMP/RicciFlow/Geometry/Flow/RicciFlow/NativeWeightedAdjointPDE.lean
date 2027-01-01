/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorAdjointGeneratorLeibniz
import RicciFlow.Geometry.Flow.RicciFlow.NativeOpenQuotientAction
import RicciFlow.Geometry.Manifold.NativeSmoothTangentTime
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # Weighted vector adjoint for the full positive conjugate row -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The rough product rule for an arbitrary smooth tangent section. -/
def tangentRoughProductContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
    ∀ (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M),
      rawBundleConnLap g (LeviCivita g) (fun y => f y • X y) x =
        f x • rawBundleConnLap g (LeviCivita g) X x +
        laplacian (LeviCivita g) g f x • X x +
        (2 : ℝ) • (LeviCivita g).toFun X x (gradientFun g f x)

/-- The explicit quotient is smooth and solves the equation in both clock conventions. -/
def nativeWeightedAdjointFieldContract (g : ℝ → SmoothRiemannianMetric I M)
    (ρ : ℝ → M → ℝ) (c T : ℝ) (Y : ℝ → ∀ x : M, TangentSpace I x) : Prop :=
  let X := fun r x => (ρ r x)⁻¹ • Y r x
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
    (fun p : ℝ × M => (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))
    (Ioo (0 : ℝ) T ×ˢ univ) ∧
  Geometry.nativeSmoothTangentTimeContract (Ioo (0 : ℝ) T) X ∧
  ∀ r ∈ Ioo (0 : ℝ) T, ∀ x : M,
    let L := rawBundleConnLap (g r) (LeviCivita (g r)) (X r) x
    let B := (LeviCivita (g r)).toFun (X r) x
      (gradientFun (g r) (fun y => Real.log (ρ r y)) x)
    let A := ricciSharp (g r) x (X r x)
    ρ r x • X r x = Y r x ∧
    HasDerivAt (fun s => X s x) (L + (2 : ℝ) • B - A) r ∧
    HasDerivAt (fun t => X (c - t) x) (-L - (2 : ℝ) • B + A) (c - r)

/-- Divide a smooth vector density by the original conjugate row on the original open set. -/
def nativeWeightedAdjointPDEContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ k : ℝ → C^∞⟮I, M; ℝ⟯,
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
    (∀ t ∈ D.regular, ∀ x, 0 < k t x) →
    (∀ t ∈ D.regular, ∀ x, HasDerivAt (fun s => k s x)
      (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t) →
    ∀ (U : TopologicalSpace.Opens M) (c T : ℝ),
    (∀ r ∈ Ioo (0 : ℝ) T, c - r ∈ D.regular) →
    let g := fun r => (S.family.metric (c - r)).restrictOpen U
    let ρ := fun r (x : U) => k (c - r) (x : M)
    ∀ Y : ℝ → ∀ x : U, TangentSpace I x,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × U => (⟨p.2, Y p.1 p.2⟩ : TangentBundle I U))
        (Ioo (0 : ℝ) T ×ˢ univ) →
      (∀ r ∈ Ioo (0 : ℝ) T, ∀ x : U, deriv (fun s => Y s x) r =
        rawBundleConnLap (g r) (LeviCivita (g r)) (Y r) x -
          ricciSharp (g r) x (Y r x) - metricScalarAt (g r) x • Y r x) →
      nativeWeightedAdjointFieldContract g ρ c T Y

omit [I.Boundaryless] [T2Space M] in
private lemma tangent_cov_smul (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (T : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (v : TangentSpace I x) :
    (LeviCivita g)
      (fun y => f y • T y) x v =
      f x • (LeviCivita g)
        (fun y => T y) x v + mvfderiv I f x v • T x := by
  let cov := LeviCivita g
  change cov (f • (fun y => T y)) x v = _
  rw [cov.isCovariantDerivativeOnUniv.leibniz T.mdifferentiableAt
    (hf.mdifferentiableAt (by simp))]
  rfl

omit [I.Boundaryless] [T2Space M] in
private lemma tangent_cov_second_smul (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (T : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    let cov := LeviCivita g
    cov (covApply cov (fun y => Z y) (fun y => f y • T y)) x (Z x) =
      f x • cov (covApply cov (fun y => Z y) (fun y => T y)) x (Z x) +
      mvfderiv I f x (Z x) • cov (fun y => T y) x (Z x) +
      mvfderiv I f x (Z x) • cov (fun y => T y) x (Z x) +
      mvfderiv I (fun y => mvfderiv I f y (Z y)) x (Z x) • T x := by
  intro cov
  let : ContMDiffCovariantDerivative cov ∞ :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivative g
  let DT : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨covApply cov Z T, contMDiffOn_univ.mp
      (covApply_contMDiffOn (cov := cov) Z.contMDiff (by simpa using T.contMDiff))⟩
  let df : M → ℝ := fun y => mvfderiv I f y (Z y)
  have hdf : ContMDiff I 𝓘(ℝ) ∞ df := fun y =>
    mvfderiv_apply_contMDiffAt_of_section (hf y) (Z.contMDiff y)
  have he : covApply cov (fun y => Z y) (fun y => f y • T y) =
      f • (fun y => DT y) + df • (fun y => T y) := by
    funext y
    exact tangent_cov_smul g f hf T y (Z y)
  rw [he, cov.isCovariantDerivativeOnUniv.add
    ((hf.smul_section DT.contMDiff).mdifferentiableAt (by simp))
    ((hdf.smul_section T.contMDiff).mdifferentiableAt (by simp))]
  change cov (fun y => f y • DT y) x (Z x) +
    cov (fun y => df y • T y) x (Z x) = _
  rw [tangent_cov_smul g f hf DT, tangent_cov_smul g df hdf T]
  exact (add_assoc _ _ _).symm

open private gradient_frame_sum from RicciFlow.Analysis.Sobolev.VectorAdjointGeneratorLeibniz

/-- The actual tangent connection Laplacian product rule, including dimension zero. -/
theorem tangent_rough_product (g : SmoothRiemannianMetric I M) :
    tangentRoughProductContract g := by
  intro f hf T x
  classical
  let cov := LeviCivita g
  let frame := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i
  have hterm (i : Fin (Module.finrank ℝ E)) :
      cov (covApply cov (frame i) (fun y => f y • T y)) x (frame i x) -
        cov (fun y => f y • T y) x (LeviCivita g (frame i) x (frame i x)) =
      f x • (cov (covApply cov (frame i) (fun y => T y)) x (frame i x) -
        cov (fun y => T y) x (LeviCivita g (frame i) x (frame i x))) +
      (mvfderiv I (fun y => mvfderiv I f y (frame i y)) x (frame i x) -
        mvfderiv I f x (LeviCivita g (frame i) x (frame i x))) • T x +
      (2 : ℝ) • (mvfderiv I f x (frame i x) • cov (fun y => T y) x (frame i x)) := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨frame i, smoothOrthoFrame_smooth g x i⟩
    have hh := tangent_cov_second_smul g f hf T Z x
    change cov (covApply cov (frame i) (fun y => f y • T y)) x (frame i x) = _ at hh
    rw [hh, tangent_cov_smul g f hf T]
    dsimp only [cov, Z, ContMDiffSection.coeFn_mk]
    simp only [smul_sub, sub_smul, two_smul]
    abel
  have hscalar :
      (∑ i : Fin (Module.finrank ℝ E),
        (mvfderiv I (fun y => mvfderiv I f y (frame i y)) x (frame i x) -
          mvfderiv I f x (LeviCivita g (frame i) x (frame i x)))) =
        laplacian (LeviCivita g) g f x :=
    rawBundleConnLap_trivial_eq_laplacian g (hf.contMDiffAt.of_le (by simp))
  have hcross : (∑ i : Fin (Module.finrank ℝ E),
      mvfderiv I f x (frame i x) • cov (fun y => T y) x (frame i x)) =
        cov (fun y => T y) x (gradientFun g f x) := by
    rw [← gradient_frame_sum g f x, map_sum]
    simp only [map_smul, frame]
  change (∑ i : Fin (Module.finrank ℝ E),
    (cov (covApply cov (frame i) (fun y => f y • T y)) x (frame i x) -
      cov (fun y => f y • T y) x (LeviCivita g (frame i) x (frame i x)))) = _
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum,
    ← Finset.sum_smul, ← Finset.smul_sum, hscalar, hcross]
  rfl

omit [T2Space M] [I.Boundaryless] [FiniteDimensional ℝ E] in
private lemma smooth_spacetime_smul (J : Set ℝ) (a : ℝ × M → ℝ)
    (Y : ℝ → ∀ x : M, TangentSpace I x)
    (ha : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ a (J ×ˢ univ))
    (hY : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M)) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, a p • Y p.1 p.2⟩ : TangentBundle I M)) (J ×ˢ univ) := by
  intro p hp
  let e := trivializationAt E (TangentSpace I : M → Type _) p.2
  have hx : p.2 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E _ p.2
  apply (e.contMDiffWithinAt_iff (e.mem_source.mpr hx)).mpr
  have h := (e.contMDiffWithinAt_iff (e.mem_source.mpr hx)).mp (hY p hp)
  refine ⟨h.1, ((ha p hp).smul h.2).congr_of_eventuallyEq_of_mem ?_ hp⟩
  have hev : ∀ᶠ z : ℝ × M in 𝓝 p, z.2 ∈ e.baseSet :=
    continuous_snd.continuousAt (e.open_baseSet.mem_nhds hx)
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with z hz
  simpa only [e.coe_linearMapAt_of_mem hz, Pi.smul_apply'] using
    (map_smul (e.linearMapAt ℝ z.2) (a z) (Y z.1 z.2))

private lemma cancel_density_terms {F : Type*} [AddCommGroup F] [Module ℝ F]
    {a : ℝ} (ha : a ≠ 0) (l R : ℝ) (X L B A d : F)
    (h : a • d + (l - R * a) • X =
      a • L + l • X + (2 : ℝ) • B - a • A - R • (a • X)) :
    d = L + (2 : ℝ) • (a⁻¹ • B) - A := by
  apply (smul_right_injective F ha)
  dsimp only
  rw [smul_sub, smul_add, smul_comm a (2 : ℝ), smul_inv_smul₀ ha]
  suffices a • d + (l - R * a) • X =
      a • L + (2 : ℝ) • B - a • A + (l - R * a) • X from add_right_cancel this
  rw [h, sub_smul, mul_smul]
  abel

private lemma weighted_point (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (hpos : 0 < f x) (d : TangentSpace I x)
    (h : f x • d + (laplacian (LeviCivita g) g f x - metricScalarAt g x * f x) • X x =
      rawBundleConnLap g (LeviCivita g) (fun y => f y • X y) x -
        ricciSharp g x (f x • X x) - metricScalarAt g x • (f x • X x)) :
    d = rawBundleConnLap g (LeviCivita g) X x +
      (2 : ℝ) • (LeviCivita g).toFun X x (gradientFun g (fun y => Real.log (f y)) x) -
      ricciSharp g x (X x) := by
  rw [tangent_rough_product g f hf X x, map_smul] at h
  rw [gradientFun_log g (hf.mdifferentiableAt (by simp)) hpos, map_smul]
  exact cancel_density_terms hpos.ne' _ _ _ _ _ _ _ h

omit [T2Space M] [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma paired_clocks (r c : ℝ) (x : M) (X : ℝ → TangentSpace I x)
    (L B A : TangentSpace I x) (h : HasDerivAt X (L + (2 : ℝ) • B - A) r) :
    HasDerivAt (fun s => X (c - s)) (-L - (2 : ℝ) • B + A) (c - r) := by
  have he := h.scomp_of_eq (c - r) ((hasDerivAt_id' (c - r)).const_sub c)
    (sub_sub_cancel c r).symm
  simp only [neg_smul, one_smul, Function.comp_def] at he
  rw [show -L - (2 : ℝ) • B + A = -(L + (2 : ℝ) • B - A) by abel]
  exact he

private lemma quotient_equation (g : ℝ → SmoothRiemannianMetric I M)
    (ρ : ℝ → M → ℝ) (c T : ℝ) (Y : ℝ → ∀ x : M, TangentSpace I x)
    (hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => ρ p.1 p.2)
      (Ioo (0 : ℝ) T ×ˢ univ))
    (hp : ∀ r ∈ Ioo (0 : ℝ) T, ∀ x, 0 < ρ r x)
    (hh : ∀ r ∈ Ioo (0 : ℝ) T, ∀ x, HasDerivAt (fun t => ρ t x)
      (laplacian (LeviCivita (g r)) (g r) (ρ r) x - metricScalarAt (g r) x * ρ r x) r)
    (hY : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M))
      (Ioo (0 : ℝ) T ×ˢ univ))
    (he : ∀ r ∈ Ioo (0 : ℝ) T, ∀ x, deriv (fun s => Y s x) r =
      rawBundleConnLap (g r) (LeviCivita (g r)) (Y r) x -
        ricciSharp (g r) x (Y r x) - metricScalarAt (g r) x • Y r x) :
    nativeWeightedAdjointFieldContract g ρ c T Y := by
  unfold nativeWeightedAdjointFieldContract
  intro X
  have hX := smooth_spacetime_smul (Ioo (0 : ℝ) T) _ Y
    (hs.inv₀ (fun p h => (hp p.1 h.1 p.2).ne')) hY
  have ht := Geometry.smooth_tangent_time_sections _ isOpen_Ioo X hX
  refine ⟨hX, ht, ?_⟩
  intro r hr x L B A
  have hmul (s : ℝ) (h : s ∈ Ioo (0 : ℝ) T) (y : M) : ρ s y • X s y = Y s y :=
    smul_inv_smul₀ (hp s h y).ne' _
  suffices hx : HasDerivAt (fun s => X s x) (L + (2 : ℝ) • B - A) r from
    ⟨hmul r hr x, hx, paired_clocks r c x _ L B A hx⟩
  have htime := ((ht.choose_spec.2.2.1 x).contDiffAt
    (isOpen_Ioo.mem_nhds hr)).differentiableAt (by simp)
  have hprod := (hh r hr x).smul htime.hasDerivAt
  have hlocal : (fun s => Y s x) =ᶠ[𝓝 r] fun s => ρ s x • X s x :=
    eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) (fun s h => (hmul s h x).symm)
  have hderiv := (hprod.congr_of_eventuallyEq hlocal).deriv.symm.trans (he r hr x)
  have hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ r) :=
    contMDiffOn_univ.mp (hs.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y _ => ⟨hr, mem_univ y⟩))
  have hslice : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => (⟨y, X r y⟩ : TangentBundle I M)) :=
    contMDiffOn_univ.mp (hX.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y _ => ⟨hr, mem_univ y⟩))
  have hfield : Y r = fun y => ρ r y • X r y := funext fun y => (hmul r hr y).symm
  rw [hfield] at hderiv
  have hx : deriv (fun s => X s x) r = L + (2 : ℝ) • B - A :=
    weighted_point (g r) (ρ r) hρ ⟨X r, hslice⟩ x (hp r hr x) _ hderiv
  rw [← hx]
  exact htime.hasDerivAt

/-- The full positive conjugate row yields the two weighted equations on every open set. -/
theorem native_weighted_adjoint_pde {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeWeightedAdjointPDEContract S := by
  unfold nativeWeightedAdjointPDEContract
  intro k hk hpos hheat U c T hreg g ρ Y hY he
  refine quotient_equation g ρ c T Y ?_ ?_ ?_ hY he
  · have hm : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × U => (c - p.1, (p.2 : M))) :=
      (contMDiff_const.sub contMDiff_fst).prodMk (contMDiff_subtype_val.comp contMDiff_snd)
    exact hk.comp hm.contMDiffOn (fun p h => ⟨hreg p.1 h.1, mem_univ _⟩)
  · exact fun r hr x => hpos (c - r) (hreg r hr) (x : M)
  · intro r hr x
    have hs : metricScalarAt (g r) x = metricScalarAt (S.family.metric (c - r)) (x : M) :=
      metricScalarAt_restrictOpen (S.family.metric (c - r)) U x
    have hl : laplacian (LeviCivita (g r)) (g r) (ρ r) x =
        ΔG (S.family.metric (c - r)) (k (c - r)) (x : M) :=
      (laplacian_restrictOpen (S.family.metric (c - r)) U (k (c - r))
        (k (c - r)).contMDiff x).trans
        (laplacian_levi_eq _ (k (c - r)).contMDiff (x : M))
    have hd := (hheat (c - r) (hreg r hr) (x : M)).scomp r
      ((hasDerivAt_id' r).const_sub c)
    rw [hl, hs]
    simpa only [neg_smul, one_smul, neg_add_rev, neg_neg, Function.comp_def,
      sub_eq_add_neg, add_comm] using! hd

end DifferentialGeometry.PDE.RicciFlow
end
