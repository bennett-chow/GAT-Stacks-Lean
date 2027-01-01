/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import LinearUse08
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcompactsharp
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurveorder
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointenlarge
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlocalorder
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointisopositive
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointhorizontal

/-! # Sharp heat propagation for the compact curve evolution -/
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

/-- Sharp heat propagation for the compact curve evolution. -/
def nativeDiscIsoMarkingPointcompactsharpContract : Prop :=
  nativeDiscIsoMarkingPointgaporderContract.{uChart, uResolution} ∧
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [CompactSpace Y] [T2Space Y] [PreconnectedSpace Y] {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D) (T : ℝ),
    Ioo 0 T ⊆ D.regular → IsSolutionOn S →
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, F) Y (S.family.metric t)
    ∀ P, nativeDiscPointHeat S T P →
    nativeDiscPointPeak μ (Module.finrank ℝ F) T P →
      nativeDiscPointPropagation S T

open private proper_unit_distance from OriginalProperLipschitzSources
open private same_heat from OriginalContinuousHeatTraceSources
open DifferentialGeometry.Integral.DivergenceTheorem
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

private lemma compact_upper {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (hS : IsSolutionOn S)
    {s b d : ℝ} (hs : s ∈ Ioo 0 d) (hb : b ∈ Ioo s d)
    (hG : Ioo 0 d ⊆ D.regular)
    (hsl : ∀ a ∈ Ioo 0 d, ∀ t ∈ Ioo a d, nativeForcingSlab S a t d)
    (hvar : nativeDiscPointCompactVariance S d) :
    ∀ h u v w, nativeCompactStart S s b d h u → nativeCompactStart S s b d (h * h) v →
      nativeCompactStart S s b d
        ⟨_, normGradSqFun_contMDiff (S.family.metric s) h.contMDiff⟩ w →
      (∀ r ∈ Ioo s d, ∀ x, u r x ^ 2 ≤ v r x) →
      ∀ x, (v b x - u b x ^ 2) / (2 * (b - s)) ≤ w b x := by
  intro h u v w hu hv hw hj
  obtain ⟨hl, K, hk, hr⟩ := (hsl s hs b hb).2 s ⟨le_rfl, hb.1⟩
  have hreg : Ioo s d ⊆ D.regular := fun _ ht => hG ⟨hs.1.trans ht.1, ht.2⟩
  have hrev := hvar s hs u v hu.2.1 hv.2.1 hj
  have hi : Ioc s b ⊆ Ioo s d := fun _ ht => ⟨ht.1, ht.2.trans_lt hb.2⟩
  refine native_variance_upper S hS s b d hb.1 hb.2 hreg ?_ u v w hu.2.1 hv.2.1 hw.2.1
    hv.2.2.2.2 hw.2.2.2.2 (fun t ht => hrev t (hi ht)) ?_
  · intro a ha
    exact (hsl s hs b hb).2 a ⟨ha.1.le, ha.2⟩
  intro ε he
  obtain ⟨C, hC⟩ := hw.2.2.2.2
  obtain ⟨N, hn, _, hN⟩ := native_initial_rate S hS s b K C (Ioo s d) hb.1 (hG hs) hk
    isOpen_Ioo hreg hi hl hr _ w hw.1 hw.2.2.1 hw.2.1.1 hw.2.2.2.1 hC hw.2.1.2
  obtain ⟨δ, hd, hδ⟩ := native_variance_trace S hS s b d K hb.1 hb.2 (hG hs) hreg hk hl hr
    h u v hu hv (ε / 2) (half_pos he)
  have hp : 0 < N + 1 := by positivity
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hb.1
    (lt_add_of_pos_right s (lt_min hd (div_pos (half_pos he) hp))))
  obtain ⟨hab, hsmall⟩ := lt_min_iff.mp ha'
  obtain ⟨had, han⟩ := lt_min_iff.mp (sub_lt_iff_lt_add'.mpr hsmall)
  have hcost := (lt_div_iff₀ hp).mp han
  refine ⟨a, ⟨ha, hab⟩, fun x => ?_⟩
  have ht := (abs_le.mp (hδ a ⟨ha, hab.le⟩ had x)).2
  have hw' : -(N * (a - s)) ≤ w a x - normGradSqFun (S.family.metric s) h x :=
    (abs_le.mp (hN a ⟨ha.le, hab.le⟩ x)).1
  linarith only [ht, hw', hcost, ha]

private lemma compact_propagation {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (T : ℝ) (hr : Ioo 0 T ⊆ D.regular)
    (hS : IsSolutionOn S) (hvar : nativeDiscPointCompactVariance S T)
    (h : ∀ a ∈ Ioo 0 T, ∃ A K, nativeScalarSmoothing S a T A K) :
    nativeDiscPointPropagation S T := by
  classical
  intro s hs f hf V hV hV₀ b hb x y
  obtain ⟨hv, hslab, _⟩ := native_disc_marking_pointheat S T hr hS
  let μ := riemannianVolumeMeasure II M (S.family.metric s)
  have hμ : IsFiniteMeasure μ := hv.2.1 s hs
  obtain ⟨A, K, hsm⟩ := h s hs
  have hsl (r) (hr : r ∈ Ico s T) := hslab r ⟨hs.1.trans_le hr.1, hr.2⟩
  have hs' : s ∈ Ico s T := ⟨le_rfl, hs.2⟩
  obtain ⟨P, hP⟩ := native_scalar_paths S hS s T A K hsl hsm
  obtain ⟨_, _, hlin⟩ := native_proper_heat_operators S s T P hS hsl
    (fun r hr g => (hP r hr g).1)
  choose! L he h1 hpos _ using hlin s hs'
  choose u hu he' hui using fun g => (hP s hs' g).2.2
  have hL : ∀ r ∈ Ioo s T, ∀ z, nativeHeatFunctional μ (A s r) (L r z) := by
    intro r hr z
    have hr' : r ∈ Ico s T := ⟨hr.1.le, hr.2⟩
    refine ⟨h1 r hr' z, fun g h' => ⟨hpos r hr' z g h', ?_⟩⟩
    rw [he r hr' z g]
    exact (hP s hs' g).2.1 h' r hr z
  have huL (g) (r) (hr : r ∈ Ioo s T) (z) : u g r z = L r z g :=
    (he' g r hr z).trans (he r ⟨hr.1.le, hr.2⟩ z g).symm
  have hlc : nativeOpenLogSlab S ⊤ b (b - s) := by
    let W : TopologicalSpace.Opens M := ⊤
    have : CompactSpace W := isCompact_iff_compactSpace.mp (show IsCompact (W : Set M) from
      isCompact_univ)
    let l : C^∞⟮II, W; ℝ⟯ := ContMDiffMap.const 1
    refine ⟨l, 0, fun _ => le_rfl, fun z =>
      (isClosed_le l.2.continuous continuous_const).isCompact, ?_⟩
    intro r _ g m
    refine ⟨fun _ => 0, integrable_zero _ _ _, le_of_eq (integral_zero _ _), ?_⟩
    intro z
    refine ⟨le_rfl, ?_⟩
    rw [neg_zero]
    exact le_of_eq (Δ_g_const g (-1) z).symm
  have hm (v : M →ᵇ ℝ) (r : ℝ) (h' : r ∈ Ioo s T) (z : M) :=
    native_heat_moment μ (A s r) ((hsm s hs').2.1 r h') (L r z) (hL r h' z) v
  have hbound (v : M →ᵇ ℝ) (r : ℝ) (h' : r ∈ Ioo s T) (z : M) : |u v r z| ≤ ‖v‖ := by
    rw [huL v r h']
    exact (hm v r h' z).2.1
  have hj (v : M →ᵇ ℝ) (r : ℝ) (h' : r ∈ Ioo s T) (z : M) :
      u v r z ^ 2 ≤ u (v * v) r z := by
    rw [huL v r h', huL (v * v) r h']
    exact (hm v r h' z).1
  have start (v : M →ᵇ ℝ) (ht : HasCompactSupport v)
      (hd : ContMDiff II 𝓘(ℝ) ∞ v) : nativeCompactStart S s b T ⟨v, hd⟩ (u v) := by
    obtain ⟨hv, ht'⟩ := hui v hd
    refine ⟨ht, hu v, ht'.mono ?_, hv, ‖v‖, fun r h' =>
      hbound v r ⟨h'.1, h'.2.trans_lt hb.2⟩⟩
    exact fun _ h' => ⟨⟨h'.1.1, h'.1.2.trans_lt hb.2⟩, h'.2⟩
  have hup (x : M) : (L b x (f * f) - (L b x f) ^ 2) / (2 * (b - s)) ≤ 1 := by
    refine native_proper_unit_variance S s b (A s b) (b - s) ⊤ hb.1 hlc
      (Eventually.of_forall fun _ => trivial) hμ ((hsm s hs').2.1 b hb)
      (sub_pos.mpr hb.1) (L b x) (hL b hb x) ?_ f hf
    intro a w ha hd hw
    let h : C^∞⟮II, M; ℝ⟯ := ⟨a, hd⟩
    have hwc : HasCompactSupport w := HasCompactSupport.of_compactSpace _
    have hwd : ContMDiff II 𝓘(ℝ) ∞ w := by
      rw [funext hw]
      exact normGradSqFun_contMDiff _ hd
    have h2 : HasCompactSupport (⇑(a * a)) := ha.mul_right (f' := (a : M → ℝ))
    have hw' := start w hwc hwd
    have hw'' : (⟨w, hwd⟩ : C^∞⟮II, M; ℝ⟯) =
        ⟨_, normGradSqFun_contMDiff (S.family.metric s) h.contMDiff⟩ := by
      ext z
      exact hw z
    rw [hw''] at hw'
    rw [← huL (a * a) b hb, ← huL a b hb, ← huL w b hb]
    exact compact_upper S hS hs hb hr hslab hvar h _ _ _ (start a ha hd)
      (start _ h2 (h * h).contMDiff) hw' (hj a) x
  have hunit (z : M) : normGradSqFun (S.family.metric b) (u f b) z ≤ 1 := by
    apply le_trans _ (hup z)
    rw [← huL _ b hb, ← huL _ b hb]
    apply (le_div_iff₀' (mul_pos two_pos (sub_pos.mpr hb.1))).mpr
    exact hvar s hs _ _ (hu f) (hu (f * f)) (hj f) b hb z
  have heq (z) : V b z = u f b z := by
    rw [he' f b hb]
    exact same_heat S hS (hsl s hs') hV (hP s hs' f).1.1 (fun w => by
      rw [hV₀]
      exact congrArg (fun g : M →ᵇ ℝ => g w) (hP s hs' f).1.2.symm) b ⟨hb.1.le, hb.2⟩ z
  rw [heq, heq]
  exact proper_unit_distance _ _ hunit x y
end

/-- The same short-time heat caps suffice for all the compact source tests. -/
theorem native_disc_iso_marking_pointcompactsharp :
    nativeDiscIsoMarkingPointcompactsharpContract := by
  refine ⟨native_disc_iso_marking_pointgaporder, ?_⟩
  intro F _ _ _ Y _ _ _ _ _ _ D S T hr hS μ P hp hcap
  have h := native_disc_marking_pointcompactsharp S T hr hS P hp hcap
  exact compact_propagation S T hr hS h.1 h.2

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointcompactsharp))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # The ordered intrinsic supremum for the original curve and higher dimensions -/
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

/-- The ordered intrinsic supremum for the original curve and higher dimensions. -/
def nativeDiscIsoMarkingPointcurveorderContract : Prop :=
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
              let X₁ := UniformSpace.Completion Z₁
              ∃ _ : CompactSpace X₁, ∃ _ : Nonempty X₁,
              ∃ e₁ : X₁ ≃ₜ N, (∀ x : Z₁, e₁ x = Q x) ∧
                (∀ u : X₁ → N, Continuous u → (∀ x : Z₁, u x = Q x) → u = e₁) ∧
                nativeDiscPointJoint h T (fun x : V => πC x.val) e₁ G) ∧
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

/-- The compact flow and physical rows are taken together from the
original curve equation. Retain the entire higher-dimensional result. -/
theorem native_disc_iso_marking_pointcurveorder :
    nativeDiscIsoMarkingPointcurveorderContract.{uChart, uResolution} := by
  obtain ⟨hprev, hsharp⟩ :=
    native_disc_iso_marking_pointcompactsharp.{uChart, uResolution, uChart, 0}
  refine ⟨hprev.1, ?_⟩
  have hcurve := (native_disc_iso_marking_pointcurvescalar.{0, uChart, uResolution, 0, 0, 0, 0}
    (gradeℂ 0)).2
  intro τ hτ hL n t ℬ 𝒞 w v₁ hw h₁ X X' _ _ π j _ i' _ s' hi hj hd hn hπ hn'
  obtain ⟨hiπ, H⟩ := hcurve τ hτ hL n t π j i' s' hi hj hd hn hπ hn'
  refine ⟨hiπ, ?_⟩
  intro Y N
  let := τ (π ≫ s')
  let := τ s'
  intro m ε q
  obtain ⟨cy, ty, tn, cn, e, he, H⟩ := H
  refine ⟨cy, ty, tn, cn, e, he, ?_⟩
  intro _ F _ _ _ hF
  obtain ⟨cY, hm, ⟨_, k, hw', hr⟩, H⟩ := H F hF
  refine ⟨cY, hm, native_disc_marking_pointcompatible n j F (fun y : Y => y.val) ?_, ?_⟩
  · exact fun p => ⟨k p, hw' p, hr p⟩
  intro aX PX aY PY hx hy VX VY
  obtain ⟨B₀, B₁, h₀, h₁', hu₀, hu₁, hflow⟩ := H aX PX aY PY hx hy
  refine ⟨B₀, B₁, h₀, h₁', hu₀, hu₁, ?_⟩
  as_aux_lemma =>
    intro H₀ H₁ T t₀ ht χ Φ ρ hs
    obtain ⟨g, φ, hf, hg, _, _, _, _, _, _, _, _, _, hsol, _, _, H⟩ :=
      hflow T t₀ ht Φ ρ hs
    refine ⟨g, φ, hf, hg, ?_⟩
    intro D S
    let : MeasurableSpace Y := borel Y
    have : BorelSpace Y := ⟨rfl⟩
    obtain ⟨h, h₀', _, _, _, _, P, hp, _, hc, k, hk, _, _, hlim⟩ := H
    have hprop := hsharp S T (fun _ h => h) hsol P hp hc
    refine ⟨(native_disc_marking_pointsource.{_, _, 0, 0, 0, _} g T).2 q e he, hsol,
      hprop, ?_⟩
    intro μ
    have hdq : DenseRange q := (funext he : ⇑e = q) ▸ e.surjective.denseRange
    obtain ⟨hall, hgap⟩ :=
      native_disc_marking_pointcurveorder S T (ht.1.trans ht.2) hprop q hdq μ k P hp hk
    refine ⟨h, h₀', P, hp, k, hk, ?_⟩
    intro ν
    refine ⟨hall, fun R hR => (hall R hR).2, ?_⟩
    let : PseudoMetricSpace Y := h.toPseudoMetricSpace
    obtain ⟨hc, hn, hr, hjoint⟩ :=
      native_disc_marking_pointmarkedcurve g h T (ht.1.trans ht.2) h₀'
    exact ⟨hlim.1, hgap h hlim.1, hlim.2, hc, hn, hr, hjoint q _ hlim.1⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointcurveorder))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # Restoring the terminal completion across omitted smooth centers -/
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

/-- Restoring the terminal completion across omitted smooth centers. -/
def nativeDiscIsoMarkingPointenlargeContract : Prop :=
  nativeDiscIsoMarkingPointcurveorderContract.{uChart, uResolution} ∧
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V] (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (T : ℝ) (t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T),
    let D := RealTimeInterval.openInterval 0 T t₀ ht
    let S : SolutionOn (I := 𝓘(ℝ, F)) (M := V) D := { base := { metric := h } }
    IsSolutionOn S → (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (h t)) →
  ∀ (Z O : TopologicalSpace.Opens V) [Nonempty Z] [PreconnectedSpace Z] [PreconnectedSpace O]
    (hle : Z ≤ O) (g : SmoothRiemannianMetric 𝓘(ℝ, F) Z)
    {N : Type*} [TopologicalSpace N] [T2Space N] (q : V → N) (G : ℝ → N → N → ℝ),
    let i : Z → O := TopologicalSpace.Opens.inclusion hle
    Continuous q → nativeDiscPrincipalRange F (Set.range i) →
    nativeDiscPointMetricLimit h T Z g →
    nativeDiscPointEnlarge Z g (fun z => q z.val) T G →
    ∀ b : SmoothRiemannianMetric 𝓘(ℝ, F) V,
      (∀ s ∈ Ioo 0 T, ∀ K : Set V, IsCompact K → K ⊆ O →
        ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ t ∈ Ico s T, ∀ y ∈ K, ∀ v : TangentSpace 𝓘(ℝ, F) y,
          l * b.inner y v v ≤ (h t).inner y v v ∧ (h t).inner y v v ≤ L * b.inner y v v) →
      ∃ k, nativeDiscPointLimit (fun t => (h t).restrictOpen O) k T ∧
        (∀ k', nativeDiscPointMetricLimit h T O k' → k' = k) ∧
        nativeDiscPointEnlarge O k (fun y => q y.val) T G

open private kahler_open from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover

private lemma local_regular_limit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y) (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T)
    (b : SmoothRiemannianMetric 𝓘(ℝ, F) Y) :
    let D := RealTimeInterval.openInterval 0 T t₀ ht
    let S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D := { base := { metric := g } }
    IsSolutionOn S → (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t)) →
    (∀ s ∈ Ioo 0 T, ∀ K : Set Y, IsCompact K →
      ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ t ∈ Ico s T, ∀ y ∈ K, ∀ v : TangentSpace 𝓘(ℝ, F) y,
        l * b.inner y v v ≤ (g t).inner y v v ∧ (g t).inner y v v ≤ L * b.inner y v v) →
    ∃ k, nativeDiscPointLimit g k T := by
  intro D S hS hk hb
  have hT := ht.1.trans ht.2
  have hfirst (x : Y) :
      let r := chartAt F x
      let H := fun t => pullbackMetricCoefficients (g t) r.symm
      ∀ V : Set F, IsCompact V → V ⊆ r.target → ∀ σ ∈ Ioo 0 T,
        ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ t ∈ Ico σ T, ∀ z ∈ V,
          (∀ u, ‖u‖ ^ 2 ≤ R * H t z u u ∧ H t z u u ≤ R * ‖u‖ ^ 2) ∧
          (H t z).IsInvertible ∧ ‖H t z‖ ≤ R ∧ ‖(H t z).inverse‖ ≤ R ∧
          ‖fderiv ℝ (H t) z‖ ≤ C ∧ ‖fderiv ℝ (fun p => (H t p).inverse) z‖ ≤ R ^ 2 * C := by
    intro r H V hV hsub σ hσ
    obtain ⟨s, hs, hsσ⟩ := exists_between hσ.1
    have horder := hb s ⟨hs, hsσ.trans hσ.2⟩
    have hclip : Ico s T ⊆ D.regular := fun _ h => ⟨hs.trans_le h.1, h.2⟩
    obtain ⟨R, C, hr, hC, hbound⟩ :=
      native_disc_interior_first S hS hk b univ s T isOpen_univ hclip
        (fun K hK _ => horder K hK)
        x V hV (fun _ hz => ⟨hsub hz, mem_univ _⟩) σ ⟨hsσ, hσ.2⟩
    refine ⟨R, C, hr, hC, ?_⟩
    intro t ht' z hz'
    obtain ⟨hord, hjet⟩ := hbound t ht' z hz'
    exact ⟨hord, native_disc_first_norm (g t) x z (hsub hz') R C hr hC hord hjet⟩
  have hcharts (x : Y) :
      let r := chartAt F x
      let H := fun t => pullbackMetricCoefficients (g t) r.symm
      ∃ Q, nativePositiveChart r.target Q ∧ TendstoLocallyUniformlyOn H Q (𝓝[<] T) r.target ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn (fun t => iteratedFDeriv ℝ k (H t))
        (iteratedFDeriv ℝ k Q) (𝓝[<] T) r.target ∧
        ∀ V : Set F, IsCompact V → V ⊆ r.target → ∀ σ ∈ Ioo 0 T,
          ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ V,
            ‖iteratedFDeriv ℝ k Q z - iteratedFDeriv ℝ k (H t) z‖ ≤ B * (T - t) := by
    intro r H
    let b' := Tensor.Coordinates.chartModelBasis F
    obtain ⟨hs, heq⟩ := native_disc_metric_equation S hS hk x
    have hsys := native_disc_metric_system b' H 0 T r.target r.open_target hs heq (hfirst x)
    have hb' (K : Set F) (hK : IsCompact K) (hsub : K ⊆ r.target) (σ : ℝ)
        (hσ : σ ∈ Ioo 0 T) :
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ K, ‖fderiv ℝ (H t) z‖ ≤ B := by
      obtain ⟨R, C, _, hC, hB⟩ := hfirst x K hK hsub σ hσ
      exact ⟨C, hC, fun t ht' z hz' => (hB t ht' z hz').2.2.2.2.1⟩
    obtain ⟨H₀, hreg, hlim, hrate⟩ :=
      native_disc_smooth_limit.{_, 0} b' (nativeDiscDual b') (nativeDiscMetricSource b')
        H H 0 T r.target _ hT hsys hb'
    have hpos : nativePositiveChart r.target H₀ := by
      refine native_disc_chart_limit r.target r.target T H H₀ r.open_target
        Subset.rfl hreg ?_ ?_ hlim (hrate 1).1
      · obtain ⟨Q, _, he', _, hQ⟩ := native_disc_physical_rates S hS hk x
        filter_upwards [Ioo_mem_nhdsLT hT] with t ht'
        exact ⟨Q t, (hQ t ht').1, fun z hz' => he' t ht' z hz'⟩
      intro z hz'
      obtain ⟨R, C, hr, _, hB⟩ :=
        hfirst x {z} isCompact_singleton (singleton_subset_iff.mpr hz') t₀ ht
      refine ⟨R, hr, ?_⟩
      filter_upwards [Ico_mem_nhdsLT ht.2] with t ht'
      exact fun v => ((hB t ht' z (mem_singleton z)).1 v).1
    exact ⟨H₀, hpos, hlim, hrate⟩
  obtain ⟨h, hh⟩ := native_disc_marking_pointlimit g T hcharts
  exact ⟨h, hh⟩

/-- Use the compact bounds only inside the larger open. Neither the
resolution centers nor an artificial boundary need separate jet data. -/
theorem native_disc_iso_marking_pointenlarge :
    nativeDiscIsoMarkingPointenlargeContract := by
  refine ⟨native_disc_iso_marking_pointcurveorder, ?_⟩
  intro F _ _ _ V _ _ _ _ _ h T t₀ ht D S hS hk Z O _ _ _ hle g N _ _ q G i hq hp hg hm b hb
  let : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) O.isOpen)
  obtain ⟨k, hlim⟩ := local_regular_limit (fun t => (h t).restrictOpen O) T t₀ ht
    (b.restrictOpen O) (isSolutionOn_restrictOpen S hS O)
    (fun t h' => kahler_open (h t) (hk t h') O) (by
      intro s hs K hK
      obtain ⟨l, L, hl, hL, hcomp⟩ :=
        hb s hs _ (hK.image continuous_subtype_val) (by
          rintro _ ⟨x, _, rfl⟩
          exact x.property)
      refine ⟨l, L, hl, hL, ?_⟩
      intro t ht' y hy v
      simp only [SmoothRiemannianMetric.restrictOpen_inner]
      exact hcomp t ht' y.val ⟨y, hy, rfl⟩ v)
  refine ⟨k, hlim, ?_, ?_⟩
  · intro k' hk'
    apply SmoothRiemannianMetric.ext_inner
    exact fun x v w => tendsto_nhds_unique (hk' x v w) (hlim.1 x v w)
  exact (native_disc_marking_pointenlarge h T (ht.1.trans ht.2) Z O hle g q G hq hp hg hm
    k hlim.1).2.2.2

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointenlarge))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # Local metric comparison through omitted smooth centers -/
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

/-- Local metric comparison through omitted smooth centers. -/
def nativeDiscIsoMarkingPointlocalorderContract : Prop :=
  nativeDiscIsoMarkingPointenlargeContract.{uChart, uResolution, uPt, uTar, uModel} ∧
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V]
    (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (B : Form F V 2)
    (ν : ℝ → C^∞⟮𝓘(ℝ, F), V; ℝ⟯) (T τ N : ℝ) (D : V → ℝ),
    τ ∈ Ioo 0 T → 0 < N → (∀ y, 0 < D y) →
    (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (h t)) →
    (∀ t ∈ Ioo 0 T, ∀ y, ν t y = 2 * Real.log (N * chartDensity (h t) y y / D y)) →
    ∀ {U : Type*} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℂ, F) ∞ U]
      [T2Space U] [SigmaCompactSpace U]
      (i : U → V) (hi : nativeDiscPointForward F i), DenseRange i →
    ∀ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U) (b : SmoothRiemannianMetric 𝓘(ℝ, F) U)
      (W : U → ℝ), nativeDiscPointTransport i h g → (∀ x, 0 < W x) →
      (∀ t ∈ Ioo 0 T, ∀ x, ν t (i x) = 2 * Real.log (riemannianVolumeDensity b (g t) x / W x)) →
      let B₁ := DifferentialForm.pullback i (SchwarzPotential.contMDiff_real_of_complex hi.1) B
      (∀ s ∈ Ioo 0 T, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Ico s T, ∀ x,
        riemannianVolumeDensity b (g t) x ≤ C * W x ∧
        ∀ v : TangentSpace 𝓘(ℝ, F) x, c * B₁ x ![v, J x v] ≤ (g t).inner x v v) →
      nativeDiscPointLocalOrder h B T τ

open DifferentialGeometry.Topology.Manifold

/-- Pull the horizontal comparison back through the invertible differential.
Only the dense open needs the weighted upper estimate. On the restored
carrier use the compact lower form and the physical determinant instead. -/
theorem native_disc_iso_marking_pointlocalorder :
    nativeDiscIsoMarkingPointlocalorderContract := by
  refine ⟨native_disc_iso_marking_pointenlarge, ?_⟩
  intro F _ _ _ V _ _ _ _ _ h B ν T τ N D hτ hN hD hk he U _ _ _ _ _ i hi hd g b W
    hg hw hv B₁ hh
  obtain ⟨hc, O, f, _, hf⟩ := hi
  let e : U ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ O :=
    ⟨f.toEquiv, SchwarzPotential.contMDiff_real_of_complex f.contMDiff,
      SchwarzPotential.contMDiff_real_of_complex f.symm.contMDiff⟩
  have hj : i = (Subtype.val : O → V) ∘ e := (funext hf).symm
  have hi' : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ i := by
    rw [hj]
    intro x
    exact (e.isLocalDiffeomorph x).comp 𝓘(ℝ, F) V (isLocalDiffeomorph_subtype_val O (e x))
  have hdense (s) (hs : s ∈ Ioo 0 T) :
      ∃ c A : ℝ, 0 < c ∧ ∀ t ∈ Ico s T, ∀ x, ν t (i x) ≤ A ∧
        ∀ v : TangentSpace 𝓘(ℝ, F) (i x),
          c * B (i x) ![v, J (i x) v] ≤ (h t).inner (i x) v v := by
    obtain ⟨c, C, hpos, _, hcomp⟩ := hh s hs
    refine ⟨c, 2 * Real.log C, hpos, ?_⟩
    intro t ht x
    obtain ⟨hvol, hl⟩ := hcomp t ht x
    constructor
    · rw [hv t ⟨hs.1.trans_le ht.1, ht.2⟩]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log
        (div_pos (riemannianVolumeDensity_pos _ _ _) (hw x))
        ((div_le_iff₀ (hw x)).mpr hvol)) (by norm_num)
    intro v
    let L := hi'.mfderivToContinuousLinearEquiv (by simp) x
    have hL : (L : TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) (i x)) =
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x := hi'.mfderivToContinuousLinearEquiv_coe (by simp) x
    have heq : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x (L.symm v) = v := by
      rw [← hL]
      exact L.apply_symm_apply v
    have ha := hl (L.symm v)
    have hp :
        B₁ x ![L.symm v, J x (L.symm v)] = B (i x) ![v, J (i x) v] := by
      dsimp only [B₁]
      rw [DifferentialForm.pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
      apply congrArg (B (i x))
      funext a
      fin_cases a
      · exact heq
      · exact (canonicalRealTangentJ_mfderiv (hc.mdifferentiable (by simp) x) _).trans
          (congrArg (J (i x)) heq)
    rw [hp, hg t, heq] at ha
    exact ha
  intro s hs K hK hpos
  obtain ⟨c, hc', hlow, hvol⟩ :=
    native_disc_marking_pointlocalorder h B ν T τ N D hτ hN hD hk he i hd hdense s hs
  obtain ⟨C, hC, hceil⟩ := hvol K hK
  obtain ⟨d, hd', hd₁⟩ := native_disc_compact_twist (h τ) B K hK hpos
  let L := (Module.finrank ℝ F : ℝ) * C ^ 2 / (c * d) ^ (Module.finrank ℝ F - 1)
  have hl := mul_pos hc' hd'
  refine ⟨c * d, max 1 L, hl, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro t ht x hx v
  have h₁ (w : TangentSpace 𝓘(ℝ, F) x) :
      c * d * (h τ).inner x w w ≤ (h t).inner x w w := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hd₁ x hx w) hc'.le).trans (hlow t ht x w)
  refine ⟨h₁ v, (native_disc_metric_ceiling (h τ) (h t) x _ _ hl hC h₁ (hceil t ht x hx) v).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)⟩
  by_cases hv' : v = 0
  · simp [hv']
  exact ((h τ).pos x v hv').le

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointlocalorder))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # Positivity and restoration on the full regular isomorphism locus -/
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

/-- Positivity and restoration on the full regular isomorphism locus. -/
def nativeDiscIsoMarkingPointisopositiveContract : Prop :=
  nativeDiscIsoMarkingPointlocalorderContract.{uChart, uResolution, uChart, 0, 0, uChart, 0, 0} ∧
  ∀ {X Y : Scheme.{0}} [IsIntegral X] (d n : ℕ)
    (p : X ⟶ Y) (i : X ⟶ Proj (gradeℂ d)) [IsClosedImmersion i]
    (j : Y ⟶ Proj (gradeℂ n)) [IsClosedImmersion j] (s : Y ⟶ Sℂ),
    i ≫ baseℂ d = p ≫ s → j ≫ baseℂ n = s →
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
      [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V] (r : V → (Sℂ ⟶ X)),
      Function.Injective r → (∀ y, r y ≫ p ≫ s = 𝟙 _) → nativeDiscPointCompatible d i F r →
    ∀ (a : (Sℂ ⟶ Y) → Fin (n + 1)) (P : ∀ g, ({l // l ≠ a g} → ℂ) → ℝ),
      let w : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
      let hw : ∀ l, w l ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
      let m := fun y => r y (IsLocalRing.closedPoint ℂ)
      let ε := fun y => nativeDiscPointEvaluation (r y)
      let H := fun y z => P (r y ≫ p) fun l => nativeDiscPatchEval (gradeℂ n) (p ≫ j) m ε
        (w (a (r y ≫ p))) (Away.isLocalizationElem (hw (a (r y ≫ p))) (hw l)) z
      nativeDiscPointAtlas (gradeℂ n) s j w hw a P →
      ∀ B : Form F V 2, nativeDiscPointModel H B →
      ∀ (U : X.Opens) (Z : TopologicalSpace.Opens V) [Nonempty Z] [PreconnectedSpace Z],
        (∀ x, x ∈ Z ↔ m x ∈ U ∧ ∃ D : Y.Opens, p (m x) ∈ D ∧ IsIso (p ∣_ D)) →
      ∀ (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (T τ : ℝ) (ht : τ ∈ Ioo 0 T),
        let D := RealTimeInterval.openInterval 0 T τ ht
        let S : SolutionOn (I := 𝓘(ℝ, F)) (M := V) D := { base := { metric := h } }
        IsSolutionOn S → (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (h t)) →
        nativeDiscPointLocalOrder h B T τ →
        ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, F) Z) {N : Type*} [TopologicalSpace N] [T2Space N]
          (q : V → N) (G : ℝ → N → N → ℝ), Continuous q → nativeDiscPointMetricLimit h T Z g →
          nativeDiscPointEnlarge Z g (fun z => q z.val) T G →
          ∃ O : TopologicalSpace.Opens V,
            (∀ x, x ∈ O ↔ ∃ D : Y.Opens, p (m x) ∈ D ∧ IsIso (p ∣_ D)) ∧
            Z ≤ O ∧ Dense (O : Set V) ∧ ∃ _ : PreconnectedSpace O, ∃ _ : SigmaCompactSpace O,
            ∃ k, nativeDiscPointLimit (fun t => (h t).restrictOpen O) k T ∧
              (∀ k', nativeDiscPointMetricLimit h T O k' → k' = k) ∧
              nativeDiscPointEnlarge O k (fun y => q y.val) T G ∧
              nativeDiscPointRetained (fun y : O => p (m y.val)) (fun y => q y.val) k T G

open private reach_open from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointreach
open private full_sections from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointfull
open private retain_principal from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointretain

/-- Restore precisely the isomorphism open of the contraction inside the
given regular source, retaining the same terminal heat distances. -/
theorem native_disc_iso_marking_pointisopositive :
    nativeDiscIsoMarkingPointisopositiveContract := by
  refine ⟨native_disc_iso_marking_pointlocalorder, ?_⟩
  intro X Y _ d n p i _ j _ s hi hj F _ _ _ V _ _ _ _ _ _ r hin hr hc a P w hw m ε H
    ha B hb U Z hne _ hZ h T τ ht D S hS hk hlocal g N _ _ q G hq hg hm
  have hpos := native_disc_marking_pointisopositive d n p i j s hi hj r hin hr hc a P ha B hb
  let A : X.Opens := ⟨{x | ∃ D : Y.Opens, p x ∈ D ∧ IsIso (p ∣_ D)}, by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨W, hx, hd⟩
    exact mem_of_superset ((p ⁻¹ᵁ W).isOpen.mem_nhds hx) fun _ hy => ⟨W, hy, hd⟩⟩
  let O : TopologicalSpace.Opens V := ⟨m ⁻¹' (A : Set X), A.isOpen.preimage hc.1.1.1⟩
  have hle : Z ≤ O := fun x hx => ((hZ x).mp hx).2
  have : ∀ y, IsLocalHom (ε y) := fun y => Scheme.isLocalHom_stalkClosedPointTo' (r y)
  let z : Z := Classical.choice hne
  have hreach := reach_open A m ε hc.1 ⟨z.val, hle z.property⟩
  have hcon : ConnectedSpace O :=
    isConnected_iff_connectedSpace.mp ⟨⟨z.val, hle z.property⟩, hreach.2⟩
  have : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  have hsig : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) O.isOpen)
  refine ⟨O, fun _ => Iff.rfl, hle, hreach.1, inferInstance, hsig, ?_⟩
  have hs := full_sections m ε hc.1 O
  have : ∀ y : O, IsLocalHom (ε y.val) := fun y => Scheme.isLocalHom_stalkClosedPointTo' _
  let e : Z → O := TopologicalSpace.Opens.inclusion hle
  have hrange : Set.range e = (fun y : O => m y.val) ⁻¹' (U : Set X) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ((hZ x.val).mp x.property).1
    · intro hy
      exact ⟨⟨y.val, (hZ y.val).mpr ⟨hy, y.property⟩⟩, rfl⟩
  have hpr : nativeDiscPrincipalRange F (Set.range e) := by
    rw [hrange]
    exact retain_principal _ _ hs U
  obtain ⟨k, hlim, hu, hmarked⟩ :=
    (native_disc_iso_marking_pointenlarge.{0, 0, _, _, _}).2 h T τ ht hS hk Z O hle g q G
      hq hpr hg hm (h τ) (fun t ht K hK hKO =>
        hlocal t ht K hK (fun x hx => hpos x (hKO hx)))
  exact ⟨k, hlim, hu, hmarked, native_disc_marking_pointretain p (fun y : O => m y.val)
    (fun y => ε y.val) (fun y => q y.val) k T G hs (ht.1.trans ht.2) hmarked.1⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointisopositive))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/

/-! # Horizontal comparison in the unshifted resolution gauge -/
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

/-- Horizontal comparison in the unshifted resolution gauge. -/
def nativeDiscIsoMarkingPointhorizontalContract : Prop :=
  nativeDiscIsoMarkingPointisopositiveContract.{uChart, uResolution, uChart, 0, 0} ∧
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
      let b := π.appTop.hom.comp b'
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
        (e : Y → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (Z₀ : Y → ℝ),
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
      ∀ (hcon : ConnectedSpace Y), (∀ l, -1 < α l) →
      IsClosedImmersion i' → Algebra.adjoin (𝒞 0) (Set.range v') = ⊤ →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) →
      (∀ p, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P₁ p) (ρ p (c p p)) w) →
      ∀ {N : Type*} [TopologicalSpace N] [T2Space N]
        (tar : N ≃ {f : Spec (CommRingCat.of ℂ) ⟶ X' // f ≫ s' = 𝟙 _}),
      let q := fun y => tar.symm ⟨(pts y).val ≫ p', by rw [Category.assoc, (pts y).property]⟩
      Continuous q →
      let I := RealTimeInterval.openInterval 0 T t₀ ht
      let S : SolutionOn (I := 𝓘(ℝ, E)) (M := Ω) I := { base := { metric := g } }
      IsSolutionOn S ∧ nativeDiscPointHorizontal g ν₀ B₁ T

/-- Normalize at one proper time using the determinant identity. Use
the same shifted path to get the horizontal estimate for every delay. -/
theorem native_disc_iso_marking_pointhorizontal :
    nativeDiscIsoMarkingPointhorizontalContract := by
  refine ⟨native_disc_iso_marking_pointisopositive, ?_⟩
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
  refine ⟨hflow, native_disc_marking_pointhorizontal Ω g ν₀ B₁ T (h.restrictOpen Ω)
    W' σ₁ σ₁.contMDiff.continuous hw' hmass ?_⟩
  change ∀ s ∈ Ioo 0 T, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Ico s T, ∀ x : Ω,
    riemannianVolumeDensity (h.restrictOpen Ω) (g t) x ≤ C * W x ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) x, c * B₁ x ![v, J x v] ≤ (g t).inner x v v
  rw [heq]
  exact hhor

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointhorizontal))

end DifferentialGeometry.PDE.RicciFlow.LinearUse
end
