/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import LinearUse10
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointuniformtrace
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointallrows

/-! # Uniform terminal trace for the original heat rows -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow.LinearUse

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart uResolution uPt uTar uModel uGrad

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- Uniform terminal trace for the original heat rows. -/
def nativeDiscIsoMarkingPointuniformtraceContract : Prop :=
  nativeDiscIsoMarkingPointmaximalContract.{uChart, uResolution} ∧
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U V : Type*} [TopologicalSpace U] [TopologicalSpace V] [ChartedSpace F U]
    [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ U] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space U] [T2Space V] [SigmaCompactSpace U] [SigmaCompactSpace V]
    [ConnectedSpace U] [ConnectedSpace V] [MeasurableSpace V]
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, F)) (M := U) D)
    (A : SolutionOn (I := 𝓘(ℝ, F)) (M := V) D) (T : ℝ) (i : U → V),
    nativeDiscPointForward F i → nativeDiscPointTransport i A.family.metric S.family.metric →
    nativeDiscPointProperMove i S.family.metric A.family.metric T →
    IsSolutionOn S → nativeVarianceGeometry S 0 T →
    ∀ {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
      {W N : Type*} [TopologicalSpace N] (p : V → N)
      (e : X ≃ₜ N) (G : ℝ → N → N → ℝ) (q : W → N) (j : W → V),
      nativeDiscPointJoint A.family.metric T p e G → DenseRange q → (∀ x, p (j x) = q x) →
    ∀ Q, nativeDiscHeatEvolution A T Q →
    ∀ s ∈ Ioo 0 T, ∀ (μ : Measure V) (k : N → Lp ℝ 2 μ),
      nativeDiscRowTrace μ q j T (Q s) k →
      nativeDiscPointUniformTrace μ p T (Q s) k ∧
      ∀ f : V →ᵇ ℝ, ∀ t ∈ Ioo s T, ∀ x y, |Q s t f y - Q s t f x| ≤
        Real.sqrt (‖f‖ ^ 2 / (2 * (t - s))) * (riemannianEDistOf (A.family.metric t) x y).toReal

open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Integral.DivergenceTheorem
open private proper_clock from OriginalScalarPathsSources
open private heat_restrict from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatmove
open private edge_ball from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatEdge

/-- Compare to constants on the resolution. The delayed spatial bound
extends by the proper dense isometry before taking the marked limit. -/
theorem native_disc_iso_marking_pointuniformtrace :
    nativeDiscIsoMarkingPointuniformtraceContract := by
  refine ⟨native_disc_iso_marking_pointmaximal, ?_⟩
  intro F _ _ _ U V _ _ _ _ _ _ _ _ _ _ _ _ _ D S A T i hi hmetric hmove hS hg
    X _ _ _ W N _ p e G q j hjoint hq hpq Q hQ s hs μ k hk
  obtain ⟨_, O, a, _, ha⟩ := hi
  let b : U ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ O :=
    ⟨a.toEquiv, SchwarzPotential.contMDiff_real_of_complex a.contMDiff,
      SchwarzPotential.contMDiff_real_of_complex a.symm.contMDiff⟩
  have hi : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ i := by
    have he : i = (Subtype.val : O → V) ∘ b := (funext ha).symm
    rw [he]
    intro x
    exact (b.isLocalDiffeomorph x).comp 𝓘(ℝ, F) V (isLocalDiffeomorph_subtype_val O (b x))
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  obtain ⟨_, hgeom, _, _, hsl⟩ := proper_clock S hg hs.1 hs.2
  obtain ⟨hc, hcmp⟩ := native_continuous_heat_trace S hS s T hsl
  have hsp (f : V →ᵇ ℝ) (t : ℝ) (ht : t ∈ Ioo s T) (x y : V) :
      |Q s t f y - Q s t f x| ≤ Real.sqrt (‖f‖ ^ 2 / (2 * (t - s))) *
        (riemannianEDistOf (A.family.metric t) x y).toReal := by
    obtain ⟨hpath, hinit⟩ := hQ s hs f
    have hw := heat_restrict S A i hi (fun r _ => hmetric r) hpath
    obtain ⟨u, hu, he⟩ := hw.2.1
    change ∀ r ∈ Ioo s T, ∀ z, Q s r f (i z) = u r z at he
    have h₀ (z : U) : |Q s s f (i z)| ≤ ‖f‖ := by
      rw [hinit, ← Real.norm_eq_abs]
      exact f.norm_coe_le_norm _
    have hB (r) (hr : r ∈ Ioo s T) (z : U) : |u r z| ≤ ‖f‖ := by
      rw [← he r hr z]
      exact abs_le.mpr
        ⟨((hcmp _ (hc (-‖f‖))).2.2 _ hw).2 (fun w => (abs_le.mp (h₀ w)).1) r
          ⟨hr.1.le, hr.2⟩ z,
         ((hcmp _ hw).2.2 _ (hc ‖f‖)).2 (fun w => (abs_le.mp (h₀ w)).2) r
          ⟨hr.1.le, hr.2⟩ z⟩
    let v : ℝ → C^∞⟮𝓘(ℝ, F), U; ℝ⟯ := fun _ => ContMDiffMap.const (‖f‖ ^ 2)
    have hv : nativeInteriorHeat S s T v := by
      refine ⟨contMDiffOn_const, ?_⟩
      intro r _ z
      unfold v
      rw [Δ_g_const]
      exact hasDerivAt_const _ _
    have hj (r) (hr : r ∈ Ioo s T) (z) : u r z ^ 2 ≤ v r z := by
      change u r z ^ 2 ≤ ‖f‖ ^ 2
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB r hr z) 2
    let C := ‖f‖ ^ 2 / (2 * (t - s))
    let g := S.family.metric t
    have hC : 0 ≤ C := div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (sub_nonneg.mpr ht.1.le))
    have hm (z : U) : normGradSqFun g (u t) z ≤ C := by
      apply (le_div_iff₀' (mul_pos two_pos (sub_pos.mpr ht.1))).mpr
      exact (native_log_variance S hS s T hgeom u v hu hv hj ‖f‖ (norm_nonneg _) hB t ht z).trans
        (sub_le_self _ (sq_nonneg _))
    let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace U := g.toPseudoMetricSpace
    let : PseudoMetricSpace V := (A.family.metric t).toPseudoMetricSpace
    obtain ⟨hiso, hd, _⟩ := hmove.2 t ⟨hs.1.trans ht.1, ht.2⟩
    rw [← (A.family.metric t).toPseudoMetricSpace_edist, ← dist_edist]
    refine hd.induction_on₂ (p := fun z w => |Q s t f w - Q s t f z| ≤
      Real.sqrt C * dist z w) ?_ ?_ x y
    · exact isClosed_le (((Q s t f).continuous.comp continuous_snd).sub
        ((Q s t f).continuous.comp continuous_fst)).abs
        (continuous_const.mul (continuous_fst.dist continuous_snd))
    intro z w
    rw [he t ht, he t ht, hiso.dist_eq, dist_edist, g.toPseudoMetricSpace_edist]
    let d := (riemannianEDistOf g z w).toReal
    have hn : 0 ≤ d := ENNReal.toReal_nonneg
    have hed := edge_ball g ((u t).contMDiff.of_le (by decide)) z w hn
      (lt_add_one d) (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g z w)).symm.le hC
      (fun a _ => hm a)
    apply abs_le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hn)
    rwa [mul_pow, Real.sq_sqrt hC, mul_comm]
  refine ⟨native_disc_marking_pointuniformtrace A.family.metric T p e G q j hjoint hq hpq
    μ (Q s) k hk ?_, hsp⟩
  intro f
  obtain ⟨r, hsr, hrt⟩ := exists_between hs.2
  refine ⟨Real.sqrt (‖f‖ ^ 2 / (2 * (r - s))), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hrt] with t ht
  intro x y
  exact (hsp f t ⟨hsr.trans ht.1, ht.2⟩ x y).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (sq_nonneg _)
      (mul_pos two_pos (sub_pos.mpr hsr))
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.1.le _) zero_le_two)))
    ENNReal.toReal_nonneg)

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointuniformtrace))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # Uniform terminal evaluation and uniqueness on every dense marked testing set -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow.LinearUse

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart uResolution uPt uTar uModel uGrad

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- Uniform terminal evaluation and uniqueness on every dense marked testing set. -/
def nativeDiscIsoMarkingPointallrowsContract : Prop :=
  (∀ (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s)),
    nativeDiscPointFiberInput τ →
  nativeDiscPointSeparatedLines τ →
  ∀ d r t : ℕ,
    let 𝒢 := gradeℂ d
    let ℬ := gradeℂ r
    let 𝒞 := gradeℂ t
    let β := Fin (d + 1)
    let l := r + 1
    let γ := Fin (t + 1)
    let v : β → MvPolynomial β ℂ := MvPolynomial.X
    let w : Fin l → MvPolynomial (Fin l) ℂ := MvPolynomial.X
    let v' : γ → MvPolynomial γ ℂ := MvPolynomial.X
    let hv : ∀ i, v i ∈ 𝒢 1 := MvPolynomial.isHomogeneous_X ℂ
    let hw : ∀ i, w i ∈ ℬ 1 := MvPolynomial.isHomogeneous_X ℂ
    let hv' : ∀ i, v' i ∈ 𝒞 1 := MvPolynomial.isHomogeneous_X ℂ
    ∀ {M X X' : Scheme.{0}} [IsIntegral M] [IsIntegral X] [IsIntegral X']
      (p₀ : M ⟶ X) (π : X ⟶ X') (i : X ⟶ Proj 𝒢) [IsClosedImmersion i]
      (j : M ⟶ Proj ℬ) [IsClosedImmersion j] (i' : X' ⟶ Proj 𝒞) [IsClosedImmersion i']
      (s' : X' ⟶ Spec (CommRingCat.of ℂ)), i' ≫ baseℂ t = s' →
      i ≫ baseℂ d = π ≫ s' → j ≫ baseℂ r = (p₀ ≫ π) ≫ s' →
      let p' := p₀ ≫ π
      ∃ _ : IsLocallyNoetherian M, ∃ _ : IsLocallyNoetherian X,
    let Y := ptsℂ (p' ≫ s')
    let Xc := ptsℂ (π ≫ s')
    let N := ptsℂ s'
    letI := τ (p' ≫ s')
    letI := τ (π ≫ s')
    letI := τ s'
    ∃ _ : CompactSpace Y, ∃ _ : T2Space Y,
    T2Space Xc ∧ CompactSpace Xc ∧ T2Space N ∧ CompactSpace N ∧
    ∀ [ConnectedSpace Xc],
      let pts := Equiv.refl Y
      let m := fun y => (pts y).val (IsLocalRing.closedPoint ℂ)
      ∀ {δ : Type*} [Fintype δ] (α : δ → ℝ) (D₀ : δ → M.Opens),
      let Ω := nativeDiscPointDomain p₀ m
      (∀ t : M, (∀ l, t ∈ D₀ l) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
    ∀ {E : Type uChart} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E],
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 → Order.krullDim X = n + 2 →
      ∀ z₀ : δ → M, Function.Injective z₀ →
      (∀ i, Order.coheight (z₀ i) = 1 ∧ (D₀ i : Set M) = (closure {z₀ i})ᶜ) →
      nativeDiscPointDivisorParameters (p' ≫ s') z₀ (n + 2) →
      (∀ l, -1 < α l) → nativeDiscPointBirational π →
      (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)) →
      ∃ _ : ChartedSpace E Y, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ Y,
      letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      ∀ (aX : (Spec (CommRingCat.of ℂ) ⟶ X) → β)
        (PX : ∀ g, ({l : β // l ≠ aX g} → ℂ) → ℝ)
        (aY : (Spec (CommRingCat.of ℂ) ⟶ X') → γ)
        (PY : ∀ g, ({l : γ // l ≠ aY g} → ℂ) → ℝ),
      nativeDiscPointAtlas 𝒢 (π ≫ s') i v hv aX PX →
      nativeDiscPointAtlas 𝒞 s' i' v' hv' aY PY →
      ∃ e : X.functionField ≃+* M.functionField,
      (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
        e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
          algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) ∧
      let V := {x : Xc // IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))}
      IsOpen {x : Xc | IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))} ∧
      ∃ _ : ChartedSpace E V, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ V,
        let rV := fun x : V => x.val.val
        let z := fun y => rV y (IsLocalRing.closedPoint ℂ)
        let ev := fun y => nativeDiscPointEvaluation (rV y)
        let hr : ∀ y, rV y ≫ π ≫ s' = 𝟙 _ := fun y => y.val.property
        nativeDiscPointCompatible d i E rV ∧
        nativeDiscPointStalkJets (π ≫ s') E rV ∧
        ∃ _ : SigmaCompactSpace V, ∃ _ : T2Space V, ∃ _ : ConnectedSpace V,
        ∃ iV : Ω → V, (∀ x, rV (iV x) = (pts x.val).val ≫ p₀) ∧
        nativeDiscPointForward E iV ∧
      let Wx := fun t y => PX t fun l => nativeDiscPatchEval 𝒢 i z ev (v (aX t))
        (Away.isLocalizationElem (hv (aX t)) (hv l)) y
      let Wy := fun t y => PY t fun l => nativeDiscPatchEval 𝒞 (π ≫ i') z ev (v' (aY t))
        (Away.isLocalizationElem (hv' (aY t)) (hv' l)) y
      let HX := fun y => Wx (rV y)
      let HY := fun y => Wy (rV y ≫ π)
      ∃ AV BV : Form E V 2, nativeDiscPointModel HX AV ∧ nativeDiscPointModel HY BV ∧
      ∀ (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T),
      let χV := T⁻¹ • (BV - AV)
      ∀ (φ : ℝ → V → ℝ) (Aₓ Bₓ : (Spec (CommRingCat.of ℂ) ⟶ X) → ℝ),
      nativeDiscPointKltFrame d i p₀ e E z₀ α (π ≫ s') rV χV T HX HY φ Aₓ Bₓ →
      ∀ u : V → ℝ, nativeDiscPointKltInitial E φ u →
      ∃ h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V,
        (∃ _ : ConnectedSpace Ω, ∃ g, nativeDiscPointTransport iV h g ∧
          nativeDiscPointProperCompact g T ∧ nativeDiscPointProperMove iV g h T) ∧
        (∀ t ∈ Ioo 0 T, ∀ x : V, ∀ v w : TangentSpace 𝓘(ℝ, E) x,
          (h t).inner x v w = localDdc (fun y =>
            (1 - t / T) * (HX x y - Aₓ (rV y)) +
              t / T * (HY x y - (Aₓ (rV y) + T * Bₓ (rV y))) + φ t y) x v (J x w)) ∧
      letI : MeasurableSpace V := borel V
      letI : BorelSpace V := ⟨rfl⟩
      let tar := Equiv.refl N
      let q := fun y => tar.symm ⟨(pts y).val ≫ p', by rw [Category.assoc, (pts y).property]⟩
      let πC := fun x : Xc => tar.symm ⟨x.val ≫ π, by rw [Category.assoc]; exact x.property⟩
      nativeDiscPointSource h T Subtype.val πC ∧
      nativeDiscPointConnectedMap πC ∧
      nativeDiscPointConnectedMap q ∧ Topology.IsQuotientMap q ∧ ConnectedSpace N ∧
      let I := RealTimeInterval.openInterval 0 T t₀ ht
      ∃ (W : TopologicalSpace.Opens Ω) (hW : Nonempty W),
        letI : Nonempty W := hW
        (∀ x : Ω, x ∈ W ↔ ∃ V : X'.Opens, π (p₀ (m x.val)) ∈ V ∧ IsIso (π ∣_ V)) ∧
        Dense (Set.range fun x : W => (x.val : Y)) ∧
        ∃ _ : PreconnectedSpace W,
          let ν := fun s => riemannianVolumeMeasure 𝓘(ℝ, E) V (h s)
          let A : SolutionOn (I := 𝓘(ℝ, E)) (M := V) I := { base := { metric := h } }
          let q₀ := fun x : W => q x.val.val
          let j := iV ∘ (Subtype.val : W → Ω)
          IsSolutionOn A ∧ nativeDiscPointLocalOrder h BV T t₀ ∧
          nativeDiscPointPropagation A T ∧
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ iV ∧
          (∃ O₁ : X'.Opens, ∀ y : N, (tar y).val (IsLocalRing.closedPoint ℂ) ∈ O₁ ↔
            ∃ x : W, q₀ x = y) ∧
          ∃ (Z₁ : TopologicalSpace.Opens V) (j₀ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ Z₁)
            (h₀' : SmoothRiemannianMetric 𝓘(ℝ, E) Z₁),
          (∀ x, (j₀ x).val = iV x.val) ∧ nativeDiscPointMetricLimit h T Z₁ h₀' ∧
          (∀ k, nativeDiscPointMetricLimit h T Z₁ k → k = h₀') ∧
          let : PreconnectedSpace Z₁ := j₀.surjective.denseRange.preconnectedSpace
            j₀.continuous
          (∃ Q, nativeDiscHeatEvolution A T Q) ∧
          ∃ l : ∀ s, N → Lp ℝ 2 (ν s),
            (∀ Q, nativeDiscHeatEvolution A T Q →
              (∀ s ∈ Ioo 0 T, nativeDiscRowTrace (ν s) q₀ j T (Q s) (l s) ∧
                ∀ r, nativeDiscRowTrace (ν s) q₀ j T (Q s) r → r = l s) ∧
              ∀ a ∈ Ioo 0 T, ∀ y,
                nativeFixedPoleHeat a T (fun s => nativeRowMeasure (ν s) (l s y)) Q) ∧
            (∀ Q, nativeDiscHeatEvolution A T Q → ∀ s ∈ Ioo 0 T,
              let : LocallyCompactSpace V :=
                Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
              let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
              nativeDiscPointProbability (ν s) q₀ j T (Q s) (l s) ∧
              nativeDiscPointDualGap (ν s) (l s)) ∧
            let : LocallyCompactSpace Z₁ :=
              Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
            let : PseudoMetricSpace Z₁ := h₀'.toPseudoMetricSpace
            let G := fun s y z =>
              let : LocallyCompactSpace V :=
                Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
              let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
              nativeDiscCompletedGap (nativeRowMeasure (ν s) (l s y))
                (nativeRowMeasure (ν s) (l s z))
            let Q := fun z : Z₁ => tar.symm
              ⟨rV z.val ≫ π, by rw [Category.assoc, hr]⟩
            (∀ x : W, Q (j₀ x) = q₀ x) ∧
              nativeDiscPointFull π rV Z₁ Q h₀' T G ∧
              nativeDiscPointGapOrder (fun z : Z₁ => (z : UniformSpace.Completion Z₁)) Q T G ∧
              nativeDiscPointIntersection p₀ π z Z₁ ∧
              (∃ O : TopologicalSpace.Opens V,
                (∀ x, x ∈ O ↔ ∃ D : X'.Opens, π (z x) ∈ D ∧ IsIso (π ∣_ D)) ∧
                Z₁ ≤ O ∧ Dense (O : Set V) ∧ ∃ _ : PreconnectedSpace O, ∃ k,
                  nativeDiscPointLimit (fun t => (h t).restrictOpen O) k T ∧
                  (∀ k', nativeDiscPointMetricLimit h T O k' → k' = k) ∧
                  nativeDiscPointFull π rV O (fun x => πC x.val.val) k T G ∧
                  nativeDiscPointEnlarge O k (fun x => πC x.val.val) T G) ∧
              let X₁ := UniformSpace.Completion Z₁
              ∃ _ : CompactSpace X₁, ∃ _ : Nonempty X₁,
              ∃ e₁ : X₁ ≃ₜ N, (∀ x : Z₁, e₁ x = Q x) ∧
                (∀ u : X₁ → N, Continuous u → (∀ x : Z₁, u x = Q x) → u = e₁) ∧
                nativeDiscPointJoint h T (fun x : V => πC x.val) e₁ G ∧
                ∀ R, nativeDiscHeatEvolution A T R → ∀ s ∈ Ioo 0 T,
                  let : LocallyCompactSpace V :=
                    Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
                  let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
                  nativeDiscPointAllRows (ν s) (fun x : V => πC x.val) T (R s) (l s) ∧
                  ∀ f : V →ᵇ ℝ, ∀ t ∈ Ioo s T, ∀ x y, |R s t f y - R s t f x| ≤
                    Real.sqrt (‖f‖ ^ 2 / (2 * (t - s))) *
                      (riemannianEDistOf (h t) x y).toReal) ∧
  ∀ (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s)),
    nativeDiscPointFiberInput τ →
  nativeDiscPointSeparatedLines τ →
  ∀ n t : ℕ,
    let ℬ := gradeℂ n
    let 𝒞 := gradeℂ t
    let w : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
    let v₁ : Fin (t + 1) → MvPolynomial (Fin (t + 1)) ℂ := MvPolynomial.X
    let hw : ∀ i, w i ∈ ℬ 1 := MvPolynomial.isHomogeneous_X ℂ
    let h₁ : ∀ i, v₁ i ∈ 𝒞 1 := MvPolynomial.isHomogeneous_X ℂ
    ∀ {X X' : Scheme.{0}} [IsIntegral X] [IsIntegral X'] (π : X ⟶ X')
      (j : X ⟶ Proj ℬ) [IsClosedImmersion j] (i' : X' ⟶ Proj 𝒞) [IsClosedImmersion i']
      (s' : X' ⟶ Sℂ), i' ≫ baseℂ t = s' → j ≫ baseℂ n = π ≫ s' →
      Order.krullDim X = 1 → (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      nativeDiscPointBirational π → (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)) →
      IsIso π ∧
      let Y := ptsℂ (π ≫ s')
      let N := ptsℂ s'
      letI := τ (π ≫ s')
      letI := τ s'
      let m := fun y : Y => y.val (IsLocalRing.closedPoint ℂ)
      let ε := fun y : Y => nativeDiscPointEvaluation y.val
      let q := fun y : Y => (⟨y.val ≫ π, by rw [Category.assoc]; exact y.property⟩ : N)
      ∃ _ : CompactSpace Y, ∃ _ : T2Space Y, T2Space N ∧ CompactSpace N ∧
      ∃ e : Y ≃ₜ N, (∀ y, e y = q y) ∧
      ∀ [ConnectedSpace Y] (F : Type uChart) [NormedAddCommGroup F] [NormedSpace ℂ F]
        [FiniteDimensional ℂ F], Module.finrank ℂ F = 1 →
        ∃ _ : ChartedSpace F Y, ∃ _ : IsManifold 𝓘(ℂ, F) ∞ Y,
        nativeDiscPointCompatible n j F (fun y : Y => y.val) ∧
        ∀ (aX : (Sℂ ⟶ X) → Fin (n + 1)) (PX : ∀ g, ({l // l ≠ aX g} → ℂ) → ℝ)
          (aY : (Sℂ ⟶ X') → Fin (t + 1)) (PY : ∀ g, ({l // l ≠ aY g} → ℂ) → ℝ),
        nativeDiscPointAtlas ℬ (π ≫ s') j w hw aX PX →
        nativeDiscPointAtlas 𝒞 s' i' v₁ h₁ aY PY →
        let VX := nativeDiscPointCurveForms (F := F) n j m ε
          (fun x => aX x.val) (fun x => PX x.val)
        let VY := nativeDiscPointCurveForms (F := F) t (π ≫ i') m ε
          (fun x => aY (x.val ≫ π)) (fun x => PY (x.val ≫ π))
        ∃ B₀ B₁ : Form F Y 2, VX B₀ ∧ VY B₁ ∧
          (∀ B, VX B → B = B₀) ∧ (∀ B, VY B → B = B₁) ∧
        let H := fun (x y : Y) => PX x.val fun l =>
          nativeDiscPatchEval ℬ j m ε (w (aX x.val))
            (Away.isLocalizationElem (hw (aX x.val)) (hw l)) y
        let K := fun (x y : Y) => PY (x.val ≫ π) fun l =>
          nativeDiscPatchEval 𝒞 (π ≫ i') m ε (v₁ (aY (x.val ≫ π)))
            (Away.isLocalizationElem (h₁ (aY (x.val ≫ π))) (h₁ l)) y
        ∀ (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T),
          let χ := T⁻¹ • (B₁ - B₀)
          ∀ (Φ : ℝ → Y → ℝ) (ρ : Y → ℝ), nativeDiscPointCurveScalar T H K χ Φ ρ →
          ∃ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y) (φ : ℝ → C^∞⟮𝓘(ℝ, F), Y; ℝ⟯),
          (∀ t ∈ Ioo 0 T, ⇑(φ t) = Φ t) ∧
          (∀ t ∈ Ioo 0 T, ∀ x : Y, ∀ v w : TangentSpace 𝓘(ℝ, F) x,
            (g t).inner x v w = localDdc (fun y =>
              (1 - t / T) * H x y + t / T * K x y + Φ t y) x v (J x w)) ∧
          let D := RealTimeInterval.openInterval 0 T t₀ ht
          let S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D := { base := { metric := g } }
          nativeDiscPointSource g T id q ∧ IsSolutionOn S ∧ nativeDiscPointPropagation S T ∧
          letI : MeasurableSpace Y := borel Y
          letI : BorelSpace Y := ⟨rfl⟩
          let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, F) Y (g t)
          ∃ h, nativeDiscPointLimit g h T ∧
          ∃ P, nativeDiscPointHeat S T P ∧
          ∃ k : ∀ s, N → Lp ℝ 2 (μ s), nativeDiscPointRows μ q T P k ∧
            let ν := fun s y => nativeRowMeasure (μ s) (k s y)
            nativeDiscPointCurveOrder S q T μ k ∧
            (∀ R, nativeDiscHeatEvolution S T R → ∀ s ∈ Ioo 0 T,
              let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
              nativeDiscPointProbability (μ s) q id T (R s) (k s) ∧
              nativeDiscPointDualGap (μ s) (k s)) ∧
            let G := fun s y z =>
              let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
              nativeDiscCompletedGap (ν s y) (ν s z)
            let : PseudoMetricSpace Y := h.toPseudoMetricSpace
            nativeDiscMarkedLimit (fun y : Y => (y : UniformSpace.Completion Y)) q T G ∧
            nativeDiscPointGapOrder (fun y : Y => (y : UniformSpace.Completion Y)) q T G ∧
            nativeDiscPointRetained (fun y => π (m y)) q h T G ∧
            let X₁ := UniformSpace.Completion Y
            ∃ _ : CompactSpace X₁, ∃ _ : Nonempty X₁,
              nativeDiscPointRate g T (fun x : Y => (x : X₁)) ∧
              ∃ e₁ : X₁ ≃ₜ N, (∀ x : Y, e₁ x = q x) ∧
                (∀ u : X₁ → N, Continuous u → (∀ x : Y, u x = q x) → u = e₁) ∧
                nativeDiscPointJoint g T q e₁ G

private lemma horizontal_variance :
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜],
  ∀ {τ : Type*} {B : Type} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β : Type*} {l : ℕ} [Fintype β] [DecidableEq β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : Fin l → B) (hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
      (p₀ : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (j : M ⟶ Proj ℬ)
      [IsClosedImmersion j] (bX : X ⟶ Spec (CommRingCat.of (ℬ 0))) [IsSeparated bX],
      p₀ ≫ bX = j ≫ Proj.toSpecZero ℬ →
    ∀ {Y : Type uResolution} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y],
      ∀ {X' : Scheme.{0}} [IsIntegral X'] (π : X ⟶ X')
        (s' : X' ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated s'] [LocallyOfFiniteType s']
        [LocallyOfFiniteType (π ≫ s')],
      let b' := nativeDiscPointScalars s'
      let p' := p₀ ≫ π
      ∀ [IsProper (p' ≫ s')],
      letI := LocallyOfFiniteType.isLocallyNoetherian (p' ≫ s')
      let _b := π.appTop.hom.comp b'
      ∀ (pts : Y ≃ {f : Spec (CommRingCat.of ℂ) ⟶ M // f ≫ p' ≫ s' = 𝟙 _}),
      let m := fun y => (pts y).val (IsLocalRing.closedPoint ℂ)
      let ε := fun y => nativeDiscPointEvaluation (pts y).val
      ∀ {δ : Type*} [Fintype δ] (α : δ → ℝ) (D₀ : δ → M.Opens),
      let Ω := nativeDiscPointDomain p₀ m
      (∀ t : M, (∀ l, t ∈ D₀ l) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
    ∀ {E : Type uChart} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y],
      letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 →
      ∀ C₀ C₁ : Form E Y 2, IsClosedReal11 C₀ → IsClosedReal11 C₁ →
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
      let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
      ∀ {κ : Type*} {A' : Type} [CommRing A'] [SetLike κ A'] [AddSubgroupClass κ A']
        (𝒞 : ℕ → κ) [GradedRing 𝒞] {γ : Type*} [Fintype γ] [DecidableEq γ]
        (v' : γ → A') (hv' : ∀ b, v' b ∈ 𝒞 1)
        (i' : X' ⟶ Proj 𝒞)
        (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E)
        (a : Y → β) (k : Y → Fin l) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
        (o : Y → γ) (P₁ : ∀ p, ({l : γ // l ≠ o p} → ℂ) → ℝ)
        (_e : Y → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (Z₀ : Y → ℝ),
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ 0 < Z₀ p) →
      (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
      (∀ p, ∀ z ∈ U p, (p₀ ≫ i) (m ((c p).symm z)) ∈ Proj.basicOpen 𝒜 (v (a p))) →
      (∀ p, ∀ z ∈ U p, j (m ((c p).symm z)) ∈ Proj.basicOpen ℬ (w (k p))) →
      (∀ p, nativeDiscRegularPatch ℬ j w hw (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (c p p) (k p)) →
      let Z := fun p z l => nativeDiscPatchEval 𝒜 (p₀ ≫ i) (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
      let ψ := fun p => D p ∘ Z p
      let ρ := fun p z (l : {l : γ // l ≠ o p}) =>
        nativeDiscPatchEval 𝒞 (p₀ ≫ π ≫ i') (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v' (o p))
          (Away.isLocalizationElem (hv' (o p)) (hv' l)) z
      (∀ p, ∀ z ∈ U p,
        (p₀ ≫ π ≫ i') (m ((c p).symm z)) ∈ Proj.basicOpen 𝒞 (v' (o p)) ∧
        ContDiffAt ℝ 2 (P p) (ψ p z) ∧ ContDiffAt ℝ 2 (P₁ p) (ρ p z) ∧
        ∀ w, 0 ≤ nativeDiscLevi (P₁ p) (ρ p z) w) →
      (∀ p, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P p) (ψ p (c p p)) w) →
      let resLift := fun p z i => nativeDiscPatchEval ℬ j (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (w (k p))
        (Away.isLocalizationElem (hw (k p)) (hw i)) z
      (∀ p, Function.Injective (fderiv ℂ (resLift p) (c p p))) →
      let resUnit := fun x =>
        let e₀ := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin l => ℂ)).symm
        let z₀ := e₀ (resLift x (c x x))
        (‖z₀‖ : ℂ)⁻¹ • z₀
      ∃ h : SmoothRiemannianMetric 𝓘(ℝ, E) Y, nativeDiscPointFubini resUnit h ∧
      (∀ k, nativeDiscPointFubini resUnit k → k = h) ∧
      ∀ (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T) (χ₀ : Form E Ω 2)
        (A₀ : Form E Ω 2) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω)
        (f₀ ν₀ : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯),
      nativeDiscPointEquivalent Ω A₀ B₀ →
      nativeDiscPointEquivalent Ω (A₀ + T • χ₀) B₁ →
      nativeDiscPointDet p₀ E m ε (n + 2) D₀ α Ω χ₀ T g ν₀ →
      ∀ (μ : Measure Ω) [Measure.IsOpenPosMeasure μ] (u : Ω → ℝ) (K₀ : ℝ),
      (∀ᵐ x ∂μ, -K₀ ≤ u x) →
      Tendsto (fun t => eLpNorm ((fun x => f₀ t x) - u) 1 μ) (𝓝[>] 0) (𝓝 0) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × Ω => f₀ p.1 p.2) (Ioo 0 T ×ˢ univ) →
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u => f₀ u x) (ν₀ t x) t) →
      (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |f₀ t x| ≤ C) →
      (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
        canonicalFundamentalForm (g t) = A₀ + t • χ₀ + manifoldDdc J (f₀ t) (f₀ t).contMDiff) →
      (∀ hn : Nonempty Ω, let S := fun p => (c p).subtypeRestr hn
       ∀ p, ∀ z ∈ U p ∩ (S p).target,
        let x := (S p).symm z
        let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (S p).symm z
        (∀ w, nativeDiscLevi (P p ∘ ψ p) z w = B₀ x ![d w, J x (d w)]) ∧
        (∀ w, nativeDiscLevi (P₁ p ∘ ρ p) z w = B₁ x ![d w, J x (d w)])) →
      ∀ (_hcon : ConnectedSpace Y), (∀ l, -1 < α l) →
      IsClosedImmersion i' → Algebra.adjoin (𝒞 0) (Set.range v') = ⊤ →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) →
      (∀ p, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P₁ p) (ρ p (c p p)) w) →
      ∀ {N : Type*} [TopologicalSpace N] [T2Space N]
        (tar : N ≃ {f : Spec (CommRingCat.of ℂ) ⟶ X' // f ≫ s' = 𝟙 _}),
      let q := fun y => tar.symm ⟨(pts y).val ≫ p', by rw [Category.assoc, (pts y).property]⟩
      Continuous q →
      let I := RealTimeInterval.openInterval 0 T t₀ ht
      let S : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) I := { base := { metric := g } }
      IsSolutionOn S ∧ nativeVarianceGeometry S 0 T ∧ nativeDiscPointHorizontal g ν₀ B₁ T := by
  intro σ A _ _ _ 𝒜 _ τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ p₀ i _ j _ bX _ hbX
    Y _ _ _ X' _ π s' _ _ _ b' p' _ b pts m ε δ _ α D₀ Ω hD
    E _ _ _ _ _ _ n hn' C₀ C₁ h₀ h₁ hnorm
    B₀ B₁ κ A' _ _ _ 𝒞 _ γ _ _ v' hv' i'₀ c U a k P o P₁
    e Z₀ hc hu hX hY hW Z D ψ ρ hpot hpa resLift hrank resUnit
  obtain ⟨h, hh, huni, step⟩ := native_disc_iso_marking_pointdet 𝒜 ℬ v hv w hw had hbw
    p₀ i j bX hbX π s' pts α D₀ hD n hn' C₀ C₁ h₀ h₁ hnorm
    𝒞 v' hv' i'₀ c U a k P o P₁ e Z₀ hc hu hX hY hW hpot hpa hrank
  refine ⟨h, hh, huni, ?_⟩
  intro T t₀ ht χ₀ A₀ g f₀ ν₀ hA hend hdet μ _ u K₀ hu₀ hlim hf hd hb hg
    hq hconn hα hi' had' hiso hpa' N _ _ tar q hcont I S₀
  have H := step T t₀ ht χ₀ A₀ g f₀ ν₀ hA hend hdet μ u K₀ hu₀ hlim hf hd hb hg
    hq hconn hα hi' had' hiso hpa' tar hcont
  have := LocallyOfFiniteType.isLocallyNoetherian (p' ≫ s')
  let : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
  let W' := fun x => Real.exp (-(ν₀ t₀ x / 2)) *
    riemannianVolumeDensity (h.restrictOpen Ω) (g t₀) x
  obtain ⟨hcan, hmass, _, σ₀, σ₁, _, hterm, _, hw', f, ν, hf', _, hsol, H⟩ := H
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hX', hV, hpar, hpatch, hsec, _⟩ := H
  let χ := χ₀ + nativeDiscPointShift Ω σ₁
  let W := fun x : Ω => Real.exp (σ₁ x.val / 2) * W' x
  have hshift := (native_disc_marking_pointshift h m ε (n + 2) D₀ α Ω W' χ₀ p₀ σ₁).mp hcan
  obtain ⟨hf₁, hd₁, hb₁, hg₁⟩ := hsol
  have hlim' : Tendsto (fun t =>
      eLpNorm ((fun x : Ω => f t x + σ₀ x.val + t * σ₁ x.val) - u) 1 μ) (𝓝[>] 0) (𝓝 0) := by
    have hid (t : ℝ) : (fun x : Ω => f t x + σ₀ x.val + t * σ₁ x.val) =
        fun x => f₀ t x := by
      funext x
      rw [hf']
      ring
    simp_rw [hid]
    exact hlim
  let : SecondCountableTopology Ω := ChartedSpace.secondCountable_of_sigmaCompact E Ω
  let F := fun t (x : Ω) => f t x + σ₀ x.val + t * σ₁ x.val
  have hF (t : ℝ) : Continuous (F t) := ((f t).contMDiff.continuous.add
    (σ₀.contMDiff.continuous.comp continuous_subtype_val)).add
      (continuous_const.mul (σ₁.contMDiff.continuous.comp continuous_subtype_val))
  obtain ⟨ξ, _, hξ, hu', _, H⟩ := native_disc_marking_pointtrace μ F u K₀ hF hu₀ hlim'
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn σ₀.contMDiff.continuous.continuousOn
  obtain ⟨B', hB⟩ :=
    isCompact_univ.exists_bound_of_continuousOn σ₁.contMDiff.continuous.continuousOn
  let u' := u - fun x : Ω => σ₀ x.val
  have hlo : ∀ᵐ x ∂ξ, -(K₀ + C) ≤ u' x := by
    filter_upwards [hu'] with x hx
    have hm := hC x.val (mem_univ _)
    rw [Real.norm_eq_abs] at hm
    change _ ≤ u x - σ₀ x.val
    linarith only [hx, (abs_le.mp hm).2]
  have he := H (fun x => σ₀ x.val) (fun x => σ₁ x.val)
    (σ₁.contMDiff.continuous.comp continuous_subtype_val)
    ⟨B', fun x => by simpa only [Real.norm_eq_abs] using hB x.val (mem_univ _)⟩
  have hid (t : ℝ) : (fun x : Ω => F t x - σ₀ x.val - t * σ₁ x.val) = fun x => f t x := by
    funext x
    dsimp [F]
    ring
  simp_rw [hid] at he
  have htrace := he
  have := LocallyOfFiniteType.jacobsonSpace (p' ≫ s')
  have : ∀ y, IsLocalHom (ε y) := fun y => Scheme.isLocalHom_stalkClosedPointTo' (pts y).val
  have hcl : ∀ t : M, IsClosed {t} → t ∈ Set.range m := by
    intro t ht'
    obtain ⟨y, he⟩ := (pts.trans (pointEquivClosedPoint (p' ≫ s'))).surjective ⟨t, ht'⟩
    exact ⟨y, congrArg Subtype.val he⟩
  have hpr : ∃ z : δ → M,
      ∀ i, Order.coheight (z i) = 1 ∧ (D₀ i : Set M) = (closure {z i})ᶜ := by
    obtain ⟨_, z, _, _, _, -, -, hz, -⟩ := hshift
    exact ⟨z, hz⟩
  obtain ⟨z, hz⟩ := hpr
  obtain ⟨hn, ⟨O, hO, hiO⟩, hΩ, _⟩ :=
    native_disc_marking_pointdomain p₀ m hsec.1.1 hcl D₀ z hz hD
  obtain ⟨r, hr, hb', hcurv⟩ :=
    native_disc_marking_pointradii h m ε (n + 2) D₀ α Ω W χ p₀ hD hcl hsec hshift
  have hcap (y : Y) (i : δ) : r y i ≤ 1 :=
    (hb' y i).2.1.trans (Real.exp_le_one_iff.mpr (by norm_num))
  obtain ⟨hframe, hχ⟩ := native_disc_marking_pointcurvature h m ε (n + 2) D₀ r α Ω W p₀ O χ
    hO hiO hnorm hD hΩ hsec hcurv
  have hframe := native_disc_marking_pointvolume h m ε (n + 2) D₀ r α Ω W p₀ hframe
  have hframe := native_disc_marking_pointunits m ε (n + 2) D₀ r α Ω W p₀ hsec hframe
  have hframe := native_disc_marking_pointparameters m ε (n + 2) D₀ r α Ω W p₀ hframe
  have hframe := native_disc_marking_pointshrink m ε (n + 2) D₀ r α Ω W p₀ hframe
  have hframe := native_disc_marking_pointdivisor m ε (n + 2) D₀ r α Ω W p₀ O hO hiO hframe
  have hframe := native_disc_marking_pointcartier m ε (n + 2) D₀ r α Ω W p₀ hnorm hD hframe
  have hframe := native_disc_marking_pointrational m ε (n + 2) D₀ r α Ω W hframe
  have hframe := native_disc_marking_pointvaluation m ε (n + 2) D₀ r α Ω W hframe
  have hframe := native_disc_marking_pointframe m ε (n + 2) D₀ r α Ω W hframe
  have hframe := native_disc_marking_pointorder m ε (n + 2) D₀ r α Ω W
    (fun y hy => (hD (m y)).mpr ((hΩ y).mp hy)) hframe
  have hbase (y : Y) :=
    (native_disc_marking_pointevaluation p' s' (pts y).val (pts y).property).2.1
  obtain ⟨hlocal, hprime, hloc⟩ := native_disc_marking_pointstalk
    m ε (n + 2) D₀ r α Ω W hn' hsec
    (fun p => hpar _ (IsManifold.chart_mem_maximalAtlas p) _
      ((chartAt E p).map_source (mem_chart_source E p)))
    (fun a => ⟨p'.appTop (b' a), fun y => hbase y a⟩) hframe
  obtain ⟨_, haxis⟩ := native_disc_marking_pointaxes (E := E) r n hn' hlocal
  have hframes := native_disc_marking_pointprime m ε r α Ω W hsec hprime
  obtain ⟨hunit, hopen, _⟩ := native_disc_divisor_locus 𝒜 v hv had p₀ i m ε r Ω D₀
    hsec.1.1 hD hΩ hcap hloc
  have hp (x : Ω) (l) : 0 < r x l := by
    exact lt_of_le_of_ne (hunit x l).1
      ((Finset.prod_ne_zero_iff (f := r x)).mp ((hopen x).mp x.property).ne' l
        (Finset.mem_univ l)).symm
  obtain ⟨hdense, _⟩ := native_disc_crossing_connected (E := E) r Ω hopen
    (fun l => (hr l).continuous) n (by
      intro y
      obtain ⟨ψ, hp, hz, _, _, I, j, _, ha⟩ := haxis y
      exact ⟨ψ, hp, hz, I, j, ha⟩)
  obtain ⟨W₀, hs, hpos, he, _⟩ := native_disc_marking_pointdensity
    (F := E) r α Ω W hdense hp hframes
  have heq : W = fun x : Ω => W₀ x * ∏ i, r x i ^ (α i) := funext he
  change ∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
    canonicalFundamentalForm (g t) = B₀ + t • χ + manifoldDdc J (f t) (f t).contMDiff ∧
    ∀ x : Ω, ν t x = 2 * Real.log (riemannianVolumeDensity (h.restrictOpen Ω) (g t) x / W x)
    at hg₁
  rw [heq] at hχ hg₁
  let S := fun p => (c p).subtypeRestr hn
  let R := fun p z =>
    let x := (c p).symm z
    let H := pullbackMetricCoefficients h (c p).symm z
    let D' := Matrix.of (fun i j => H (e p i) (e p j))
    Z₀ p * Real.sqrt D'.det * (W₀ x * ∏ i, r x i ^ (α i))
  let W₁ := fun x : Ω => W₀ x * ∏ i, r x i ^ (α i)
  have hp' (x : Ω) : 0 < W₁ x :=
    mul_pos (hpos _) (Finset.prod_pos fun l _ => Real.rpow_pos_of_pos (hp x l) _)
  have hall (p) (z) (hz : z ∈ (S p).target) :
      let x := (S p).symm z
      let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (S p).symm z
      let L' := fun y => 2 * Real.log (R p y)
      ContDiffAt ℝ 2 L' z ∧ ∀ w, χ x ![d w, J x (d w)] = nativeDiscLevi L' z w := by
    intro x d L'
    obtain ⟨hs, _, hframe, _⟩ := native_disc_restricted_frames h Ω hn (c p) (hc p).1
    obtain ⟨hs', he⟩ := native_disc_marking_pointgauge (h.restrictOpen Ω) (g t₀)
      W₁ (ν t₀) χ hp' (hg₁ t₀ ht).2.2 hχ (S p) hs (e p) (Z₀ p) (hc p).2 z hz
    have ha : L' =ᶠ[𝓝 z] nativeDiscPointLog (h.restrictOpen Ω) W₁ (S p) (e p) (Z₀ p) := by
      filter_upwards [(S p).open_target.mem_nhds hz] with y hy
      have hfr : pullbackMetricCoefficients (h.restrictOpen Ω) (S p).symm y =
          pullbackMetricCoefficients h (c p).symm y := hframe hy
      have hv : ((S p).symm y).val = (c p).symm y := (c p).subtypeRestr_symm_apply hn hy
      simp only [nativeDiscPointLog, L', R, W₁, hfr, hv]
    refine ⟨hs'.congr_of_eventuallyEq ha, fun v => (he v).trans ?_⟩
    unfold nativeDiscLevi
    rw [(ha.fderiv (𝕜 := ℝ)).fderiv_eq]
  have hproj (l : β) := hV _ ((Proj.isAffineOpen_basicOpen 𝒜 (v l) (hv l)
    Nat.one_pos).preimage i)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hvar,
    _, _, _, _, _, _, _⟩ :=
    native_disc_iso_smoothing 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hsec.1 hD hΩ hcap hloc hn h hh.1 hr n hn' C₀ C₁ h₀ h₁ haxis b hbase hproj
      T t₀ ht χ W₀ g f ν hterm hs.continuous hpos hχ ξ u' (K₀ + C) hlo htrace hf₁ hd₁ hb₁ hg₁
      𝒞 v' hv' π i'₀ c U a k P o P₁ e Z₀ hc hu (fun p z hz => (hpatch p z hz).1.1)
      (fun p z hz => (hpatch p z hz).2.1.1) hpot hpa
      (fun p z hz => hpar (c p) (hc p).1 z ((hu p).2.2.1 hz))
      (fun p z hz => ⟨(hall p z hz.2).1, (hq hn p z hz).1, (hq hn p z hz).2,
        (hall p z hz.2).2⟩) hconn hα hi' had' hiso
      (fun p _ => (hpatch p _ (hu p).2.2.2).2.2.1) (fun p _ => hpa' p)
  obtain ⟨hflow, hhor⟩ :=
    native_disc_iso_horizontal 𝒜 ℬ v hv w hw had hbw p₀ i j bX hbX O hO hiO m ε r α Ω D₀
      hsec.1 hD hΩ hcap hloc hn h hh.1 hr n hn' C₀ C₁ h₀ h₁ haxis b hbase hproj
      T t₀ ht χ W₀ g f ν hterm hs.continuous hpos hχ ξ u' (K₀ + C) hlo htrace hf₁ hd₁ hb₁ hg₁
      𝒞 v' hv' π i'₀ c U a k P o P₁ e Z₀ hc hu (fun p z hz => (hpatch p z hz).1.1)
      (fun p z hz => (hpatch p z hz).2.1.1) hpot hpa
      (fun p z hz => hpar (c p) (hc p).1 z ((hu p).2.2.1 hz))
      (fun p z hz => ⟨(hall p z hz.2).1, (hq hn p z hz).1, (hq hn p z hz).2,
        (hall p z hz.2).2⟩) hconn hα hi' had' hiso
      (fun p z hz => (hpatch p z hz).2.2.1) hpa'
  refine ⟨hflow, hvar, native_disc_marking_pointhorizontal Ω g ν₀ B₁ T (h.restrictOpen Ω)
    W' σ₁ σ₁.contMDiff.continuous hw' hmass ?_⟩
  change ∀ s ∈ Ioo 0 T, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Ico s T, ∀ x : Ω,
    riemannianVolumeDensity (h.restrictOpen Ω) (g t) x ≤ C * W x ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) x, c * B₁ x ![v, J x v] ≤ (g t).inner x v v
  rw [heq]
  exact hhor

private lemma horizontal_slice :
  ∀ {τ : Type*} {B : Type} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β : Type*} {l : ℕ} [Fintype β] [DecidableEq β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : Fin l → B) (hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
      (p₀ : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (j : M ⟶ Proj ℬ)
      [IsClosedImmersion j] (bX : X ⟶ Spec (CommRingCat.of (ℬ 0))) [IsSeparated bX],
      p₀ ≫ bX = j ≫ Proj.toSpecZero ℬ →
    ∀ {Y : Type uResolution} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y],
      ∀ {X' : Scheme.{0}} [IsIntegral X'] (π : X ⟶ X')
        (s' : X' ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated s'] [LocallyOfFiniteType s']
        [LocallyOfFiniteType (π ≫ s')],
      let b' := nativeDiscPointScalars s'
      let p' := p₀ ≫ π
      ∀ [IsProper (p' ≫ s')],
      letI := LocallyOfFiniteType.isLocallyNoetherian (p' ≫ s')
      let _b := π.appTop.hom.comp b'
      ∀ (pts : Y ≃ {f : Spec (CommRingCat.of ℂ) ⟶ M // f ≫ p' ≫ s' = 𝟙 _}),
      let m := fun y => (pts y).val (IsLocalRing.closedPoint ℂ)
      let ε := fun y => nativeDiscPointEvaluation (pts y).val
      ∀ {δ : Type*} [Fintype δ] (α : δ → ℝ) (D₀ : δ → M.Opens),
      let Ω := nativeDiscPointDomain p₀ m
      (∀ t : M, (∀ l, t ∈ D₀ l) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
    ∀ {E : Type uChart} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y],
      letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 →
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      ∀ {κ : Type*} {A' : Type} [CommRing A'] [SetLike κ A'] [AddSubgroupClass κ A']
        (𝒞 : ℕ → κ) [GradedRing 𝒞] {γ : Type*} [Fintype γ] [DecidableEq γ]
        (v' : γ → A') (hv' : ∀ b, v' b ∈ 𝒞 1)
        (i' : X' ⟶ Proj 𝒞)
        (c : Y → OpenPartialHomeomorph Y E)
        (a : Y → β) (k : Y → Fin l) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
        (o : Y → γ) (P₁ : ∀ p, ({l : γ // l ≠ o p} → ℂ) → ℝ),
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ p ∈ (c p).source) →
      (∀ p, nativeDiscRegularPatch ℬ j w hw (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (c p p) (k p)) →
      let Z := fun p z l => nativeDiscPatchEval 𝒜 (p₀ ≫ i) (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
      let ψ := fun p => D p ∘ Z p
      let ρ := fun p z (l : {l : γ // l ≠ o p}) =>
        nativeDiscPatchEval 𝒞 (p₀ ≫ π ≫ i') (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v' (o p))
          (Away.isLocalizationElem (hv' (o p)) (hv' l)) z
      nativeDiscPointGerms 𝒜 (p₀ ≫ i) v hv m ε a P →
      nativeDiscPointGerms 𝒞 (p₀ ≫ π ≫ i') v' hv' m ε o P₁ →
      let H₀ := fun p => P p ∘ ψ p
      let H₁ := fun p => P₁ p ∘ ρ p
      ∀ U : Y → Set E, (∀ p, IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
      ∀ C₀ C₁ : Form E Y 2,
      nativeDiscPointBackground c U H₀ C₀ → nativeDiscPointBackground c U H₁ C₁ →
      let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
      let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
      let resLift := fun p z i => nativeDiscPatchEval ℬ j (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (w (k p))
        (Away.isLocalizationElem (hw (k p)) (hw i)) z
      (∀ p, Function.Injective (fderiv ℂ (resLift p) (c p p))) →
      ∀ (T t₀ : ℝ) (_ht : t₀ ∈ Ioo 0 T) (χ₀ : Form E Ω 2)
        (A₀ : Form E Ω 2) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω)
        (f₀ ν₀ : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯),
      nativeDiscPointEquivalent Ω A₀ B₀ →
      nativeDiscPointEquivalent Ω (A₀ + T • χ₀) B₁ →
      nativeDiscPointDet p₀ E m ε (n + 2) D₀ α Ω χ₀ T g ν₀ →
      ∀ (μ : Measure Ω) [Measure.IsOpenPosMeasure μ] (u : Ω → ℝ) (K₀ : ℝ),
      (∀ᵐ x ∂μ, -K₀ ≤ u x) →
      Tendsto (fun t => eLpNorm ((fun x => f₀ t x) - u) 1 μ) (𝓝[>] 0) (𝓝 0) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × Ω => f₀ p.1 p.2) (Ioo 0 T ×ˢ univ) →
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u => f₀ u x) (ν₀ t x) t) →
      (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |f₀ t x| ≤ C) →
      (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
        canonicalFundamentalForm (g t) = A₀ + t • χ₀ + manifoldDdc J (f₀ t) (f₀ t).contMDiff) →
      ∀ (_hcon : ConnectedSpace Y), (∀ l, -1 < α l) →
      IsClosedImmersion i' → Algebra.adjoin (𝒞 0) (Set.range v') = ⊤ →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) →
      ∀ {N : Type*} [TopologicalSpace N] [T2Space N]
        (tar : N ≃ {f : Spec (CommRingCat.of ℂ) ⟶ X' // f ≫ s' = 𝟙 _}),
      let q := fun y => tar.symm ⟨(pts y).val ≫ p', by rw [Category.assoc, (pts y).property]⟩
      Continuous q →
      let I := RealTimeInterval.openInterval 0 T t₀ _ht
      let S : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) I := { base := { metric := g } }
      IsSolutionOn S ∧ nativeVarianceGeometry S 0 T ∧ nativeDiscPointHorizontal g ν₀ B₁ T := by
  intro τ B _ _ _ ℬ _ β l _ _ v hv w hw had hbw M X _ _ p₀ i _ j _ bX _ hbX
    Y _ _ _ X' _ π s' _ _ _ b' p' _ b pts m ε δ _ α D₀ Ω hD
    E _ _ _ _ _ _ n hn' hnorm κ A' _ _ _ 𝒞 _ γ _ _ v' hv' i'₀ c a k P o P₁
    hc₀ hW Z D ψ ρ hP hP₁ H₀ H₁ U hU C₀ C₁ h₀ h₁ B₀ B₁ resLift hrank
    T t₀ ht χ₀ A₀ g f₀ ν₀ hA hend hdet μ _ u K₀ hu₀ hlim hf hd hl hg
    hcy hα hi' had' hiso N _ _ tar q hcont
  have : ∀ y, IsLocalHom (ε y) := fun y => Scheme.isLocalHom_stalkClosedPointTo' (pts y).val
  have hs : nativeDiscPointSections E m ε :=
    native_disc_marking_pointsections ℬ j w hw hbw E m ε fun p =>
      ⟨c p, k p, (hc₀ p).1, (hc₀ p).2, hW p⟩
  obtain ⟨V₀, ho₀, hv₀, _⟩ :=
    native_disc_marking_pointambient 𝒜 (p₀ ≫ i) v hv m ε a P c hs hc₀ hP
  obtain ⟨V₁, ho₁, hv₁, _⟩ :=
    native_disc_marking_pointambient 𝒞 (p₀ ≫ π ≫ i'₀) v' hv' m ε o P₁ c hs hc₀ hP₁
  choose V₂ hV₂ ho₂ hx₂ using fun p => mem_nhds_iff.mp (hW p).1
  let U' := fun p => V₀ p ∩ V₁ p ∩ V₂ p ∩ U p
  have hu' (p) : IsOpen (U' p) ∧ U' p ⊆ (c p).target ∧ c p p ∈ U' p :=
    ⟨(((ho₀ p).1.inter (ho₁ p).1).inter (ho₂ p)).inter (hU p).1,
      fun _ h => (hU p).2.1 h.2,
      ⟨⟨(ho₀ p).2.2, (ho₁ p).2.2⟩, hx₂ p⟩, (hU p).2.2⟩
  obtain ⟨_, _, _, proper⟩ :=
    horizontal_variance 𝒜 ℬ v hv w hw had hbw
      p₀ i j bX hbX π s' pts α D₀ hD n hn' C₀ C₁ h₀.1 h₁.1 hnorm
      𝒞 v' hv' i'₀ c U' a k P o P₁ (fun _ => Module.finBasis ℝ E) (fun _ => 1)
      (fun p => ⟨(hc₀ p).1, one_pos⟩) (fun p => ⟨(hc₀ p).2, hu' p⟩)
      (fun p z h => (hv₀ p z h.1.1.1).1) (fun p _ h => hV₂ p h.1.2) hW
      (fun p z h => ⟨(hv₁ p z h.1.1.2).1, (hv₀ p z h.1.1.1).2.1.of_le (by simp),
        (hv₁ p z h.1.1.2).2.1.of_le (by simp), fun w => by
          by_cases hw : w = 0
          · simp [hw, nativeDiscLevi]
          exact ((hv₁ p z h.1.1.2).2.2.1 w hw).le⟩)
      (fun p => (hv₀ p _ (ho₀ p).2.2).2.2.1) hrank
  exact proper T t₀ ht χ₀ A₀ g f₀ ν₀ hA hend hdet μ u K₀ hu₀ hlim hf hd hl hg
    (fun hn p z hz => ⟨h₀.2.2 Ω hn p z ⟨hz.1.2, hz.2⟩, h₁.2.2 Ω hn p z ⟨hz.1.2, hz.2⟩⟩)
    hcy hα hi' had' hiso (fun p => (hv₁ p _ (ho₁ p).2.2).2.2.1) tar hcont

open private paired_slice enlarged_sharp from LinearUse08
open private levi_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointleviflow
open private retain_principal from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointretain

set_option maxHeartbeats 400000 in
-- Checking both nested completions against one scalar witness exceeds the default limit.
/-- Use exactly the solution and markings returned by the scalar construction.
Any dense marked testing family determines the same terminal rows. -/
theorem native_disc_iso_marking_pointallrows :
    nativeDiscIsoMarkingPointallrowsContract.{uChart, uResolution} := by
  have hfull := (native_disc_iso_marking_pointkltprimitives (gradeℂ 0) :
    nativeDiscIsoMarkingPointkltprimitivesContract.{_, 0, 0, 0, 0, 0, _} (gradeℂ 0)).2
  refine ⟨?_, ?_⟩
  · intro τ hτ hL d r t 𝒢 ℬ 𝒞 β l γ v w v' hv hw hv'
      M X X' _ _ _ p₀ π i _ j _ i'₀ _ s' hi' hi hj p'
    obtain ⟨hs', hsX, hsY, _, _, _, _, hn, hnx, H⟩ :=
      hfull τ hτ hL d r t p₀ π i j i'₀ s' hi' hi hj
    refine ⟨hn, hnx, ?_⟩
    intro Y Xc N
    let := τ (p' ≫ s')
    let := τ (π ≫ s')
    let := τ s'
    obtain ⟨cY, tY, tX, cX, tN, cN, _, _, H⟩ := H
    refine ⟨cY, tY, tX, cX, tN, cN, ?_⟩
    intro _ pts m δ _ α D₀ Ω hD E _ _ _ _ n hn' hd z₀ hz₀ hd₀ hpar hα hπ htar
    have : IsProper (baseℂ d) := (native_disc_marking_pointgrading d).2.2.2.2.1
    have : IsProper (baseℂ r) := (native_disc_marking_pointgrading r).2.2.2.2.1
    have : IsProper (π ≫ s') := by rw [← hi]; infer_instance
    have : IsProper (p' ≫ s') := by rw [← hj]; infer_instance
    have hd' : Order.krullDim X = ↑(n + 2) := by simpa using hd
    have hdim := (native_disc_marking_pointstalks p₀ (p' ≫ s') (π ≫ s')
      (Category.assoc _ _ _).symm z₀ D₀ (n + 2) hd' hd₀ hD hpar).2.1
    have hdV : nativeDiscPointHeight (π ≫ s') (Module.finrank ℂ E) := hn'.symm ▸ hdim
    obtain ⟨_, _, _, CY, hy, k, H⟩ := H α D₀ hD n hn' hd z₀ hz₀ hd₀ hpar
    refine ⟨CY, hy, ?_⟩
    let : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
    intro hnorm aX PX aY PY hx hy'
    obtain ⟨hc₀, hW₀, hP, hP₁, U, hU, C₀, C₁, h₀, h₁, _, _, hrank, _, _, _, _, _, e, he,
      _, _, hcP, hcy, _, H⟩ := H hnorm aX PX aY PY hx hy'
    let ε := fun y => nativeDiscPointEvaluation (pts y).val
    let c := fun p : Y => chartAt E p
    let a := fun y => aX ((pts y).val ≫ p₀)
    let P := fun y => PX ((pts y).val ≫ p₀)
    let o := fun y => aY ((pts y).val ≫ p')
    let P₁ := fun y => PY ((pts y).val ≫ p')
    have cx := native_disc_marking_pointgrading d
    have cm := native_disc_marking_pointgrading r
    have cy := native_disc_marking_pointgrading t
    have hj₀ : j ≫ baseℂ r = p₀ ≫ π ≫ s' := hj.trans (Category.assoc _ _ _)
    obtain ⟨_, _, ⟨bX, hb, -, hbX⟩, _⟩ := cm.2.2.2.2.2 j p₀ (π ≫ s') hj₀
    have : ∀ y, IsLocalHom (ε y) := fun y =>
      Scheme.isLocalHom_stalkClosedPointTo' (pts y).val
    have hW (p : Y) :=
      (native_disc_marking_pointconstants r j (p' ≫ s') hj
        (fun y => (pts ((c p).symm y)).val) (fun y => (pts ((c p).symm y)).property)
        (c p p) (k p)).2.mp (hW₀ p)
    have proper := paired_slice 𝒢 ℬ v hv w hw cx.2.1 cm.2.1
      p₀ i j bX hbX π s' pts α D₀ hD n hn' hnorm
      𝒞 v' hv' i'₀ c a k P o P₁ hc₀ hW hP hP₁ U hU C₀ C₁ h₀ h₁ hrank
    have delayed := horizontal_slice 𝒢 ℬ v hv w hw cx.2.1 cm.2.1
      p₀ i j bX hbX π s' pts α D₀ hD n hn' hnorm
      𝒞 v' hv' i'₀ c a k P o P₁ hc₀ hW hP hP₁ U hU C₀ C₁ h₀ h₁ hrank
    have stop :=
      (native_disc_iso_marking_pointstop.{uChart, 0, 0, 0, 0, _, 0, 0, 0}).2
        𝒢 ℬ v hv w hw cx.2.1 cm.2.1 p₀ i j bX hbX π s' pts α D₀ hD n hn' hnorm
        𝒞 v' hv' i'₀ c a k P o P₁ hc₀ hW hP hP₁ U hU C₀ C₁ h₀ h₁ hrank
    refine ⟨e, he, ?_⟩
    intro V
    obtain ⟨ho, cV, hmV, H⟩ := H
    refine ⟨ho, cV, hmV, ?_⟩
    intro rV z ev hr
    obtain ⟨himm, _, _, hc, hs₂, hjet, _, hcon, iV, hiV, _, hreach, hfor, _, H⟩ := H
    have hpc : ConnectedSpace Ω := hreach.2.1
    have hprin : nativeDiscPrincipalRange E (range iV) := by
      let O : X.Opens := ⟨{x | ∃ D : X.Opens, x ∈ D ∧ IsIso (p₀ ∣_ D)}, by
        apply isOpen_iff_mem_nhds.mpr
        rintro x ⟨D, hx, hd⟩
        exact mem_of_superset (D.isOpen.mem_nhds hx) fun _ hy => ⟨D, hy, hd⟩⟩
      have : ∀ v, IsLocalHom (ev v) := fun v => Scheme.isLocalHom_stalkClosedPointTo' (rV v)
      rw [show range iV = z ⁻¹' (O : Set X) from Set.ext hreach.2.2.2.2]
      exact retain_principal z ev hjet.1 O
    have hreg := native_disc_marking_pointcompatible d i E rV himm
    refine ⟨hreg, hjet.2, hc, hs₂, hcon, iV, hiV, hfor, ?_⟩
    as_aux_lemma =>
      intro Wx Wy HX HY
      obtain ⟨AV, BV, hA, hB, _, _, H⟩ := H
      refine ⟨AV, BV, hA, hB, ?_⟩
      intro T t₀ ht χV φ Aₓ Bₓ hframe u hu
      have hpr := (native_disc_marking_pointkltframe d i p₀ e E z₀ α (π ≫ s')
        rV χV T HX HY φ Aₓ Bₓ inferInstance hnorm hr (fun v => v.property)
        hdV hreg hjet.2).mp hframe
      let : MeasurableSpace V := borel V
      have : BorelSpace V := ⟨rfl⟩
      have hcφ : ∀ᶠ s in 𝓝[>] 0, Continuous (φ s) := by
        filter_upwards [Ioo_mem_nhdsGT (ht.1.trans ht.2)] with s hs
        exact hpr.1.continuousOn.comp_continuous
          (continuous_const.prodMk continuous_id) fun _ => ⟨hs, mem_univ _⟩
      obtain ⟨hm, hch, lower, hlow, _⟩ :=
        (native_disc_marking_pointkltinitial (F := E) (V := V)).2 φ u hcφ hu
      obtain ⟨⟨_, _, L, _, _, heq, htr⟩, _, _, _, hDpos, _, _, h, f, ν, hf, hp, hν, _, g, hg, _,
        _, _, hjointV, hjoint, hpath, step⟩ := (H T t₀ ht).2 φ Aₓ Bₓ hpr
      obtain ⟨hm', hl', hch'⟩ := htr u lower hm hlow hch
      obtain ⟨_, _, heA, heB, _, _, _, _, _, _, _, _, hdet, hstart⟩ := step
      obtain ⟨_, _, _, μ, _, _, _, _, _, hm₀, _, _, hu₀, hl⟩ := hstart _ _ hm' hl' hch'
      have H₁ := hl hα hπ
      have htarget := H₁.2.2 htar
      let hR := SchwarzPotential.contMDiff_real_of_complex hfor.1
      let f₀ := fun t => (⟨(f t) ∘ iV, (f t).contMDiff.comp hR⟩ : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯)
      obtain ⟨_, hcomp, hunit, hlift⟩ := proper T t₀ ht _ _ g f₀ _ heA heB hdet (μ.comap iV) _ _
        hu₀.1 hu₀.2 hpath.1 hpath.2.1 hpath.2.2.1 hpath.2.2.2
        hcy hα inferInstance cy.2.1 H₁.1 (Equiv.refl N) htarget.2.1.1
      obtain ⟨hflow, hvar, hhor⟩ := delayed T t₀ ht _ _ g f₀ _ heA heB hdet (μ.comap iV) _ _
        hu₀.1 hu₀.2 hpath.1 hpath.2.1 hpath.2.2.1 hpath.2.2.2
        hcy hα inferInstance cy.2.1 H₁.1 (Equiv.refl N) htarget.2.1.1
      have hk := fun t ht => (hp.2.2.2 t ht).1
      have hcompV := (native_disc_iso_marking_pointtargetform.{uChart, 0, uChart, 0, 0}).2
        p₀ π t i'₀ Ω iV hfor hreach.2.2.1 (fun y => (pts y).val) rV hiV aY PY
        c U BV C₁ hc₀ (fun y => (hU y).2.2) hB h₁
      obtain ⟨hAflow, hlocal⟩ := hcompV.2 g h ν T t₀ ((n + 2).factorial : ℝ) _ ht
        (by positivity) hDpos hk hν hjointV hg hflow hhor
      as_aux_lemma =>
        have hmove := native_disc_marking_pointpropermove iV g h T hfor hprin hg hcomp
        have hstop := stop T _ _ g f₀ _ ⟨heA, heB, hdet, hpath⟩ hjoint (μ.comap iV) _ _
          hu₀.1 hu₀.2 hcy hα (Equiv.refl Xc) hcP.1 (fun y => (hcP.2 y).isPreconnected)
        refine ⟨h, ⟨hpc, g, hg, hcomp, hmove⟩, ?_, ?_⟩
        · intro s hs x v w
          let Φ := fun s y => φ s y - Aₓ (rV y) - s * Bₓ (rV y)
          have he :
              (fun y => (1 - s / T) * (HX x y - Aₓ (rV y)) +
                s / T * (HY x y - (Aₓ (rV y) + T * Bₓ (rV y))) + φ s y) =
              fun y => (1 - s / T) * HX x y + s / T * HY x y + Φ s y :=
            funext (heq s x)
          have hf' : ⇑(f s) = Φ s := hf s hs
          rw [he]
          obtain ⟨hk, ha⟩ := hp.2.2.2 s hs
          have hz := congrArg (fun D : Form E V 2 => D x ![v, J x w]) ha
          rw [canonicalFundamentalForm_apply _ hk.1, hk.1] at hz
          refine hz.trans ?_
          rw [levi_pair T s HX HY AV BV hA hB (Φ s)
            (by rw [← hf']; exact (f s).contMDiff)]
          change AV x ![v, J x w] + s * χV x ![v, J x w] +
            manifoldDdc J (f s) (f s).contMDiff x ![v, J x w] = _
          rw [manifoldDdc_eq_localDdc, hf']
        as_aux_lemma =>
          intro tar q πC
          obtain ⟨hcπ, hcq, hqm, hcN, W, hW, hmem, hdW, hwc, H⟩ := htarget
          refine ⟨?_, hcπ, hcq, hqm, hcN, ?_⟩
          · apply (native_disc_marking_pointsource.{_, _, _, _, _, 0} h T).1 iV g
              Subtype.val πC hmove continuous_subtype_val hcπ
            have heq : (Subtype.val : V → Xc) ∘ iV =
                fun x => (⟨(pts x.val).val ≫ p₀, by
                  rw [Category.assoc, ← Category.assoc p₀]; exact (pts x.val).property⟩ : Xc) :=
              funext fun x => Subtype.ext (hiV x)
            rw [heq]
            exact hstop
          intro I
          refine ⟨W, hW, hmem, hdW, hwc, ?_⟩
          intro ν A q₀ j₀
          obtain ⟨hs, hO, Z, e₀, g₀, hj₀, ht₀, hu₀, hex, ρ, hρ, hdlim⟩ := H
          have hsharp : nativeDiscPointPropagation A T :=
            enlarged_sharp g h T t₀ ht iV hfor hg hmove hunit
          have hdual : ∀ Q, nativeDiscHeatEvolution A T Q → ∀ s ∈ Ioo 0 T,
              let : LocallyCompactSpace V :=
                Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
              let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
              nativeDiscPointProbability (ν s) q₀ j₀ T (Q s) (ρ s) ∧
              nativeDiscPointDualGap (ν s) (ρ s) := by
            intro Q hQ s hS
            let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
            let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
            obtain ⟨_, _, hslice⟩ := hmove.1 s hS
            have : CompactSpace (UniformSpace.Completion V) := (hslice s ⟨le_rfl, hS.2⟩).2.1
            have hdq : DenseRange q₀ := hqm.surjective.denseRange.comp hdW hcq.1
            have prob := native_disc_marking_pointprobability (ν s) q₀ j₀ T (Q s) (ρ s) hdq
              ((hρ Q hQ).1 s hS).1
            exact ⟨prob, native_disc_marking_pointdualgap (ν s) q₀ j₀ T (Q s) (ρ s) prob⟩
          refine ⟨hAflow, hlocal, hsharp, hs, hO, Z, e₀, g₀, hj₀, ht₀, hu₀, hex, ρ, hρ, hdual, ?_⟩
          let : PreconnectedSpace Z := e₀.surjective.denseRange.preconnectedSpace e₀.continuous
          let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
          let : PseudoMetricSpace Z := g₀.toPseudoMetricSpace
          obtain ⟨htrace, hfull⟩ := hdlim
          have hint := native_disc_marking_pointmaximal p₀ π (fun x : Ω => m x.val) z iV
            W Z (fun x => congrArg (fun a : Sℂ ⟶ X => a (IsLocalRing.closedPoint ℂ)) (hiV x))
            hreach.2.2.2.2 hmem e₀ e₀.surjective hj₀
          obtain ⟨R, hR⟩ := hex
          have hgap := native_disc_marking_pointgaporder A T (ht.1.trans ht.2) hsharp hmove.1
            ν ρ R hR (hρ R hR).2 (fun s hs' => (hdual R hR s hs').2)
            (fun z : Z => (z : UniformSpace.Completion Z)) _ hfull.1
          refine ⟨htrace, hfull, hgap, hint, ?_, ?_⟩
          · let O : X.Opens := ⟨{x | ∃ D : X.Opens, x ∈ D ∧ IsIso (p₀ ∣_ D)}, by
              apply isOpen_iff_mem_nhds.mpr
              rintro x ⟨D, hx, hd⟩
              exact mem_of_superset (D.isOpen.mem_nhds hx) fun _ hy => ⟨D, hy, hd⟩⟩
            have hinj : Function.Injective rV := fun _ _ h => Subtype.ext (Subtype.ext h)
            have : Nonempty Z := hW.map e₀
            obtain ⟨O', hopen, hsub, hdens, hpre, hsig, k, hjet', hu, hm, hret⟩ :=
              (native_disc_iso_marking_pointisopositive.{uChart, 0, uChart, 0, 0}).2
                d t π i i'₀ s' hi hi' rV hinj hr hreg aY PY hy' BV hB O Z hint
                h T t₀ ht hAflow hk hlocal g₀ (fun x : V => πC x.val) _
                (hcπ.1.comp continuous_subtype_val) ht₀ ⟨hfull.1, hgap⟩
            exact ⟨O', hopen, hsub, hdens, hpre, k, hjet', hu, ⟨hm.1, hret⟩, hm⟩
          let X₁ := UniformSpace.Completion Z
          have hcx : CompactSpace X₁ := hfull.1.choose.symm.compactSpace
          have hnx : Nonempty X₁ := Nonempty.map (fun x : W => (e₀ x : X₁)) hW
          have hq₀ (x : Ω) : πC (iV x).val = q x.val :=
            congrArg tar.symm (Subtype.ext (by
              change rV (iV x) ≫ π = _
              exact (congrArg (fun f => f ≫ π) (hiV x)).trans
                (Category.assoc (pts x.val).val p₀ π)))
          have hall := native_disc_marking_pointmarked (fun z : Z => (z : X₁))
            _ h T (fun x : V => πC x.val) _ hfull.1
            (fun mark hmark =>
              hlift W hmem iV h Z e₀ g₀ (fun x : V => πC x.val) hs hg hmove hj₀ ht₀
                (hcπ.1.comp continuous_subtype_val) hq₀ mark
                (fun x => (hmark (e₀ x)).trans (htrace x)))
          obtain ⟨e₁, he₁, hu₁, hj⟩ := hall
          refine ⟨hcx, hnx, e₁, he₁, hu₁, hj, ?_⟩
          intro P hP s hs'
          have hdq : DenseRange q₀ := hqm.surjective.denseRange.comp hdW hcq.1
          let S : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) I := { base := { metric := g } }
          obtain ⟨htr, hgrad⟩ :=
            (native_disc_iso_marking_pointuniformtrace.{uChart, uResolution}).2
              S A T iV hfor hg hmove hflow hvar (fun x : V => πC x.val) e₁ _ q₀ j₀ hj hdq
              (fun x => hq₀ x.val)
              P hP s hs' (ν s) (ρ s) ((hρ P hP).1 s hs').1
          let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
          let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
          exact ⟨native_disc_marking_pointallrows (ν s) _ T (P s) (ρ s) htr, hgrad⟩
  exact (native_disc_iso_marking_pointcurveorder.{uChart, uResolution}).2

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointallrows))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end
