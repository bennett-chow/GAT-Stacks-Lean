/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted application on positive intervals of the given restart.
-/
import IncomingAffineHeat
import IdentityCover
import ShiftedSolution
import OutgoingFamily

/-! # Proper completions of the supplied positive solution

Apply the incoming theorem to the identity on the outgoing variety.
The positive-time classes have ambient Kähler representatives. The
limiting class at zero need not have such a representative. No bound
uniform down to zero is used.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open AlgebraicGeometry.ProjectiveComplexPoints MMPCheck.Projective
namespace DifferentialGeometry.PDE.RicciFlow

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

universe uChart

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

open MMPCheck AlgebraicGeometry.AffineComplexCoordinates

set_option maxHeartbeats 1600000 in
-- Instantiate the geometric theorem repeatedly on the same projective variety.
/-- Use the two positive times t/2 and (t+L)/2 to identify the completion
at each proper time t in the given regular atlas. -/
theorem _root_.MMPCheck.proper_slices :
  ∀ d r : ℕ,
    let 𝒢 := gradeℂ d
    let ℬ := gradeℂ r
    ∀ {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
      (p₀ : M ⟶ X) (i : X ⟶ Proj 𝒢) [IsClosedImmersion i]
      (j : M ⟶ Proj ℬ) [IsClosedImmersion j] (s' : X ⟶ Sℂ),
      i ≫ baseℂ d = s' → j ≫ baseℂ r = p₀ ≫ s' →
      let π := 𝟙 X
      let p' := p₀ ≫ π
      ∃ _ : IsLocallyNoetherian M, ∃ _ : IsLocallyNoetherian X,
    ∃ _ : CompactSpace M,
    let Y := ptsℂ (p' ≫ s')
    let Xc := ptsℂ (π ≫ s')
    let N := ptsℂ s'
    letI := ordinaryTopology (p' ≫ s')
    letI := ordinaryTopology (π ≫ s')
    letI := ordinaryTopology s'
    ∃ _ : CompactSpace Y, ∃ _ : T2Space Y,
    T2Space Xc ∧ CompactSpace Xc ∧ T2Space N ∧ CompactSpace N ∧
    ConnectedSpace Xc ∧
      let pts := Equiv.refl Y
      let m := fun y => (pts y).val (IsLocalRing.closedPoint ℂ)
      let δ := ExceptionalIndex p₀
      letI : Fintype δ := exceptionalFintype p₀
      let Ω := nativeDiscPointDomain p₀ m
    ∀ {E : Type uChart} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      [FiniteDimensional ℂ E],
      ∀ n : ℕ, Module.finrank ℂ E = n + 2 → Order.krullDim X = n + 2 →
      ∀ _ : AlgebraicGeometry.Smooth (p' ≫ s'),
      (∃ U : X.Opens, Nonempty U ∧ IsIso (p₀ ∣_ U)) →
      ExceptionalCrossings p₀ →
      let z₀ := exceptionalPrime p₀
      (∀ i, Order.coheight (z₀ i) = 1) ∧
      ∀ _ : (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)),
      ∃ e : X.functionField ≃+* M.functionField,
      ∃ he : respects_stalks p₀ e,
      (∀ f : X.functionField ≃+* M.functionField, respects_stalks p₀ f → f = e) ∧
      letI : Algebra ℂ X.functionField :=
        ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection (π ≫ s'))).toAlgebra
      (∃ volStar : ⋀[X.functionField]^(Module.finrank ℂ E)
        (KaehlerDifferential ℂ X.functionField), volStar ≠ 0) ∧
      ∀ vol₀ : ⋀[X.functionField]^(Module.finrank ℂ E) (KaehlerDifferential ℂ X.functionField),
      vol₀ ≠ 0 →
      ∃ Q : Module.Basis (Fin (Module.finrank ℂ E)) X.functionField
        (KaehlerDifferential ℂ X.functionField),
      exteriorPower.ιMulti X.functionField (Module.finrank ℂ E) Q = vol₀ ∧
      ∀ R : Module.Basis (Fin (Module.finrank ℂ E)) X.functionField
        (KaehlerDifferential ℂ X.functionField),
      exteriorPower.ιMulti X.functionField (Module.finrank ℂ E) R = vol₀ →
      ∀ (KX : AlgebraicCycle X ℤ) (KM : AlgebraicCycle M ℤ),
      IsCanonicalDivisorOf (π ≫ s') (RingEquiv.refl X.functionField) (fun _ => rfl) R KX →
      IsCanonicalDivisorOf (p₀ ≫ π ≫ s') e (field_pullback_constants p₀ (π ≫ s') e he) R KM →
      ∀ ℓ : ℕ, 0 < ℓ →
      let v := fun x : X => (ℓ : ℤ) * KX x
      (∀ x : X, ∃ d, LocalEquation v x d) →
      (∃ (U : X → X.Opens) (d₀ : X → X.functionField), (∀ x, x ∈ U x) ∧ (∀ x, d₀ x ≠ 0) ∧
        ∀ j, ∀ x ∈ U j, Order.coheight x = 1 → Scheme.ord (d₀ j) x = v x) ∧
      (∃! P : AlgebraicCycle M ℤ, PullbackOrders p₀ e v P) ∧
      ∀ (P : AlgebraicCycle M ℤ) (α : δ → ℝ), PullbackOrders p₀ e v P →
      (∀ i, -1 < α i) →
      (∀ y : M, (KM y : ℝ) = (P y : ℝ) / ℓ + ∑ j, Set.indicator {z₀ j} (fun _ => α j) y) →
      ∀ {κ : Type*} (U : κ → X.Opens) (d₀ : κ → X.functionField)
        (cover : ∀ x : X, ∃ j, x ∈ U j) (hd₀ : ∀ j, d₀ j ≠ 0),
      (∀ j, ∀ x ∈ U j, Order.coheight x = 1 → Scheme.ord (d₀ j) x = v x) →
      ∃ ht₀ : ∀ j k, ∀ x ∈ U j, x ∈ U k →
        ∃ u : X.presheaf.stalk x, IsUnit u ∧
          d₀ j = algebraMap (X.presheaf.stalk x) X.functionField u * d₀ k,
      (cartier_pullback_cycle p₀ e he U d₀ cover hd₀ ht₀).exists.choose = P ∧
      (∀ i j, p₀ (z₀ i) ∈ U j →
        α i = (KM (z₀ i) : ℝ) - (Scheme.ord (e (d₀ j)) (z₀ i) : ℝ) / ℓ) ∧
      ∃ _ : ChartedSpace E Y, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ Y,
      letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) Ω.isOpen)
      ∃ f : OverPoint (π ≫ s') → Projectivization ℂ (Fin (d + 1) → ℂ),
      ∃ hf : Topology.IsClosedEmbedding f,
      (∀ (y : OverPoint (π ≫ s')) (P : MvPolynomial (Fin (d + 1)) ℂ), P.IsHomogeneous 1 →
        (P ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
          MvPolynomial.eval (f y).rep P = 0)) ∧
      (∀ H : κ → (Sℂ ⟶ X) → ℝ,
        (WeightTransitions (Subtype.val : OverPoint (π ≫ s') → _) U d₀ H ∧
          ∀ j (y : OverPoint (π ≫ s')), y.val (IsLocalRing.closedPoint ℂ) ∈ U j →
          0 < H j y.val) ↔
        ∃! h : ∀ q : OverPoint (π ≫ s'), CartierNorm v q.val,
          FrameSquares v Subtype.val U d₀ H h) ∧
      ∀ h : ∀ q : OverPoint (π ≫ s'), CartierNorm v q.val,
      let H := metricWeights (π ≫ s') v d₀ h
      FrameSquares v Subtype.val U d₀ H h ∧
      WeightTransitions (Subtype.val : OverPoint (π ≫ s') → _) U d₀ H ∧
      (∀ j (y : OverPoint (π ≫ s')), y.val (IsLocalRing.closedPoint ℂ) ∈ U j →
        0 < H j y.val) ∧
      ∀ _ : (∀ j (y : OverPoint (π ≫ s')), y.val (IsLocalRing.closedPoint ℂ) ∈ U j →
        AmbientSmoothGerm (fun a => (f a).rep) y (fun a => cartierNormValue (h a) (d₀ j))),
      ∀ (L : ℝ), 0 < L →
      ∀ {ι : Ioo 0 L → Type*} (K : ∀ c : Ioo 0 L, KahlerCover (fun y => (f y).rep) (ι c)),
      let V := {x : Xc // IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))}
      IsOpen {x : Xc | IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))} ∧
      (∃ _ : ChartedSpace E V, ∃ _ : IsManifold 𝓘(ℂ, E) ∞ V,
        AnalyticGerms E (fun y => (f y).rep) (Subtype.val : V → Xc)) ∧
      ∀ {Z : Type} [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ, E) ∞ Z]
        (lab : Z → Xc), Function.Injective lab →
      Set.range lab = {x : Xc | IsRegularLocalRing (X.presheaf.stalk
        (x.val (IsLocalRing.closedPoint ℂ)))} →
      AnalyticGerms E (fun y => (f y).rep) lab →
      ∃ _ : T2Space Z, ∃ _ : SigmaCompactSpace Z, ∃ _ : ConnectedSpace Z,
      (∀ c, ∃! F : Form E Z 2, ModelsCover (K c) lab F) ∧
      ∀ B : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E,
      letI : MeasurableSpace Z := borel Z
      let volZ := HermitianVolume (Subtype.val ∘ lab) Q B ℓ U d₀ H
      ∀ C : ℝ, 0 < C →
      (∃! ν : Measure Z, volZ C ν) ∧
      ∀ ν : Measure Z, volZ C ν →
      (∀ χ : Form E Z 2, FrameSlope (Subtype.val ∘ lab) U H ℓ χ ↔ DensitySlope ν B χ) ∧
      let D := ambientDdc (F := E) (Subtype.val : Xc → _) f hf
        (Subtype.val ∘ lab)
      ∀ (A χ : Form E Z 2),
      (∀ c (F : Form E Z 2), ModelsCover (K c) lab F → D.mkQ F = D.mkQ A + c.val • D.mkQ χ) →
      DensitySlope ν B χ →
      ∀ (φ : ℝ → C^∞⟮𝓘(ℝ, E), Z; ℝ⟯) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Z),
      PositiveSolution L A χ ν φ g →
      nativeDiscPointSource g L lab id ∧
      ∀ t ∈ Ioo 0 L, ∃ a T : ℝ, a < t ∧ t < a + T ∧
        nativeDiscPointSource (fun s => g (a + s)) T lab id := by
  intro d r 𝒢 ℬ M X _ _ p₀ i _ j _ s' hi₀ hj₀ π p'
  have hi : i ≫ baseℂ d = π ≫ s' := by rw [hi₀]; exact (Category.id_comp s').symm
  have hj : j ≫ baseℂ r = p' ≫ s' := by simp only [hj₀, p', π, Category.comp_id]
  let := ordinaryTopology (p' ≫ s')
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  obtain ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, H⟩ :=
    incoming_affine_heat d r d p₀ π i j i s' hi₀ hi hj
  refine ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, ?_⟩
  intro pts m δ Ω E _ _ _ _ n hn hd sm ho hcr z₀
  let : Fintype δ := exceptionalFintype p₀
  obtain ⟨height, HH⟩ := H n hn hd sm ho hcr
  refine ⟨height, ?_⟩
  intro hnX
  have hπ : ∃ W : X.Opens, Nonempty W ∧ IsIso (π ∣_ W) :=
    ⟨⊤, ⟨⟨genericPoint X, by simp⟩⟩, inferInstance⟩
  obtain ⟨_, _, _, _, _, _, _, e, he, hu, H₀⟩ := HH hnX hπ
  refine ⟨e, he, hu, ?_⟩
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection (π ≫ s'))).toAlgebra
  refine ⟨H₀.1, ?_⟩
  intro vol₀ hvol₀
  obtain ⟨Q, hQ, H₁⟩ := H₀.2 vol₀ hvol₀
  refine ⟨Q, hQ, ?_⟩
  intro R hR KX KM hKX hKM ℓ hℓ v hlocal
  have : IsProper (baseℂ d) := (native_disc_marking_pointgrading d).2.2.2.2.1
  have : IsProper (baseℂ r) := (native_disc_marking_pointgrading r).2.2.2.2.1
  have : IsProper (π ≫ s') := by rw [← hi]; infer_instance
  have : IsProper (p' ≫ s') := by rw [← hj]; infer_instance
  have : IsProper (p₀ ≫ π ≫ s') := by rw [← Category.assoc]; infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace (π ≫ s')
  obtain ⟨hc, hp, H₂⟩ := H₁ R hR KX KM hKX hKM ℓ hℓ hlocal
  refine ⟨hc, hp, ?_⟩
  intro P α hP ha hdisc κ U d₀ cover hd₀ hord
  obtain ⟨ht₀, heq, hα, H₃⟩ := H₂ P α hP ha hdisc U d₀ cover hd₀ hord
  refine ⟨ht₀, heq, hα, ?_⟩
  obtain ⟨cs, mf, f, hf, hf₁, f', _, hf₂, hw, H₄⟩ := H₃ hnX
  refine ⟨cs, mf, f, hf, hf₁, hw, ?_⟩
  intro h H'
  obtain ⟨hframe, htw, hpos, H₅⟩ := H₄ h
  refine ⟨hframe, htw, hpos, ?_⟩
  intro hs L hL ι K V
  let q := complexPointMap (π ≫ s') s' π rfl
  have hq : ∀ y, (q y).val = y.val := fun y => Category.comp_id y.val
  have hcov := fun c : Ioo 0 L =>
    identity_cover (π ≫ s') s' (Category.id_comp s') i f f' hf₁ hf₂ q hq (K c)
  let c₀ : Ioo 0 L := ⟨L / 2, half_pos hL, half_lt_self hL⟩
  obtain ⟨K₀, _⟩ := hcov c₀
  obtain ⟨hop, hatlas, H₆⟩ := H₅ hs (K c₀) K₀
  refine ⟨hop, hatlas, ?_⟩
  intro Z _ _ _ lab hpZ hrange hgl
  obtain ⟨tz, sz, cz, _, _, _, _, _, _, H₇⟩ := H₆ lab hpZ hrange hgl
  refine ⟨tz, sz, cz, ?_, ?_⟩
  · intro c
    obtain ⟨_, _, HH'⟩ := H₅ hs (K c) K₀
    obtain ⟨_, _, _, F, _, hF, _, huF, _⟩ := HH' lab hpZ hrange hgl
    exact ⟨F, hF, huF⟩
  intro B volZ C hC
  let : MeasurableSpace Z := borel Z
  obtain ⟨hμ, H₈⟩ := H₇ B C hC
  refine ⟨hμ, ?_⟩
  intro ν hν
  obtain ⟨hslope, _⟩ := H₈ ν hν
  refine ⟨hslope, ?_⟩
  intro D A χ hclass hsl φ g hsol
  suffices h : ∀ t ∈ Ioo 0 L, ∃ a T : ℝ, a < t ∧ t < a + T ∧
      nativeDiscPointSource (fun s => g (a + s)) T lab id from
    ⟨outgoing_source_of_shifts g L lab h, h⟩
  intro t ht
  let a := t / 2
  let T := L / 2
  have ha : a ∈ Ioo 0 L := ⟨half_pos ht.1, (half_lt_self ht.1).trans ht.2⟩
  have he : a + T < L := by unfold a T; linarith [ht.2]
  have he₀ : 0 < a + T := add_pos ha.1 (half_pos hL)
  have ht' : t < a + T := by unfold a T; linarith [ht.2]
  have hτ : a ∈ Ioo 0 T := ⟨ha.1, by unfold a T; linarith [ht.2]⟩
  let c : Ioo 0 L := ⟨a, ha⟩
  let c' : Ioo 0 L := ⟨a + T, he₀, he⟩
  obtain ⟨K', hK'⟩ := hcov c'
  obtain ⟨_, _, H₆'⟩ := H₅ hs (K c) K'
  obtain ⟨_, _, _, F, F', hF, hF', _, _, H₇'⟩ := H₆' lab hpZ hrange hgl
  have ea : D.mkQ F = D.mkQ (A + a • χ) := by
    rw [hclass c F hF, map_add, map_smul]
  have eb : D.mkQ F' = D.mkQ (A + a • χ) + T • D.mkQ χ := by
    rw [hclass c' F' ((hK' lab F').mpr hF'), map_add, map_smul, add_assoc, ← add_smul]
  have H₈' := (H₇' B C hC).2 ν hν
  have hsrc := H₈'.2 T a hτ (A + a • χ) χ ea eb hsl _ _ _
    (shifted_solution hsol ha he.le)
  exact ⟨a, T, half_lt_self ht.1, ht', outgoing_identity_source hsrc.2.1⟩

end DifferentialGeometry.PDE.RicciFlow
end
