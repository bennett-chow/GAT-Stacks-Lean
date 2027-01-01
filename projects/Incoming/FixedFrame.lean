/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming scalar equation.
-/
import KltFrame

/-! # The scalar frame for fixed local equations and a fixed rational basis

The two order hypotheses use the same determinant ideals and generators as
the original frame. The resulting ratio refers to that very basis and those
equations before any positive-time solution is chosen.
-/

noncomputable section

open Set Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

variable {X M : Scheme.{0}} {n : ℕ}

variable [IsIntegral X] [IsIntegral M] [IsLocallyNoetherian X] [IsLocallyNoetherian M]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)

/-- Construct the incoming frame directly from its two codimension-one
order clauses. Each generator spans the image ideal of the minors in the
indicated function field. The affine background corrections are zero. -/
theorem fixed_klt_frame
    (i : X ⟶ Proj (gradeℂ n)) (s : X ⟶ Sℂ) [IsProper s]
    (p : M ⟶ X)
    (Xn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (e : X.functionField ≃+* M.functionField)
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (r : V → (Sℂ ⟶ X)) (hr : ∀ v, r v ≫ s = 𝟙 _)
    (hreg : ∀ v, IsRegularLocalRing (X.presheaf.stalk (r v (IsLocalRing.closedPoint ℂ))))
    (hdim : nativeDiscPointHeight s (Module.finrank ℂ F))
    (hc : nativeDiscPointCompatible n i F r) (hjet : nativeDiscPointStalkJets s F r)
    (E : Module.Basis Iₙ ℂ F) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (U : X → X.Opens) (d : X → X.functionField)
    (hd : ∀ j, j ∈ U j ∧ d j ≠ 0)
    (ht : ∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x)
    (a : X → Fin (n + 1)) (S : X → (Sℂ ⟶ X) → ℝ) (hw : KltWeights s i U a S)
    (hs : ∀ j v, r v (IsLocalRing.closedPoint ℂ) ∈ U j →
      let x := r v (IsLocalRing.closedPoint ℂ)
      ∀ b : X.presheaf.stalk x, IsUnit b →
        d j = algebraMap (X.presheaf.stalk x) X.functionField b * d x →
        S x (r v) = ‖nativeDiscPointEvaluation (r v) b‖ ^ 2 * S j (r v))
    {C : ℝ} (hC : 0 < C) (h : SmoothRiemannianMetric II V)
    {A B : Form F V 2} {H K : V → V → ℝ} (ha : nativeDiscPointModel H A)
    (hb : nativeDiscPointModel K B) (T : ℝ)
    (hχ : ∀ v, ∀ u w : TangentSpace II v,
      (T⁻¹ • (B - A)) v ![u, w] = (-2 / (ℓ : ℝ)) *
        localDdc (fun y => Real.log (S (r v (IsLocalRing.closedPoint ℂ)) (r y))) v u w) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars s)).toAlgebra
    ∀ Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField),
    (∀ x : X, Order.coheight x = 1 →
      let A := X.presheaf.stalk x
      let δx := fun u : Iₙ → A => Q.det fun l => KaehlerDifferential.D ℂ X.functionField
        (algebraMap A X.functionField (u l))
      ∃ g : X.functionField, g ≠ 0 ∧
        Submodule.span A (Set.range δx) = Submodule.span A {g} ∧
        (ℓ : ℝ) * Scheme.ord g⁻¹ x = (Scheme.ord (d x) x : ℝ)) →
    (∀ x : M, Order.coheight x = 1 →
      let A := M.presheaf.stalk x
      let δx := fun u : Iₙ → A => e (Q.det fun l => KaehlerDifferential.D ℂ X.functionField
        (e.symm (algebraMap A M.functionField (u l))))
      ∃ g : M.functionField, g ≠ 0 ∧
        Submodule.span A (Set.range δx) = Submodule.span A {g} ∧
        (ℓ : ℝ) * Scheme.ord g⁻¹ x =
          (Scheme.ord (e (d (p x))) x : ℝ) +
            ℓ * ∑ j, Set.indicator {z j} (fun _ => α j) x) →
    ∃ R, IsKltRatio r Q E ℓ U d S C h R ∧
      ∀ (φ : ℝ → C^∞⟮II, V; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II V),
        ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × V => φ q.1 q.2) (Ioo 0 T ×ˢ univ) →
        (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ D : ℝ, ∀ t ∈ Icc a b, ∀ v, |φ t v| ≤ D) →
        (∀ t ∈ Ioo 0 T, CanonicalKahler.Hermitian (g t) ∧
          canonicalFundamentalForm (g t) =
            A + t • (T⁻¹ • (B - A)) + manifoldDdc J (φ t) (φ t).contMDiff) →
        (∀ t ∈ Ioo 0 T, ∀ v, HasDerivAt (fun u => φ u v)
          (2 * Real.log (riemannianVolumeDensity h (g t) v / R v)) t) →
        nativeDiscPointKltFrame n i p e F z α s r (T⁻¹ • (B - A)) T H K
          (fun t v => φ t v) (fun _ => 0) (fun _ => 0) := by
  intro Q hX hM
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars s)).toAlgebra
  let m := fun v => r v (IsLocalRing.closedPoint ℂ)
  have hu (j) (v) (hv : m v ∈ U j) : ∃ b : X.presheaf.stalk (m v), IsUnit b ∧
      d j = algebraMap (X.presheaf.stalk (m v)) X.functionField b * d (m v) ∧
      S (m v) (r v) = ‖nativeDiscPointEvaluation (r v) b‖ ^ 2 * S j (r v) := by
    obtain ⟨b, hb, heq⟩ := ht j (m v) hv
    exact ⟨b, hb, heq, hs j v hv b hb heq⟩
  have hS (v) : 0 < S (m v) (r v) := ((hw (m v)).2 (r v) (hr v) (hd _).1).1
  obtain ⟨R, hR⟩ := klt_ratio i s Xn r hr hreg hdim hc hjet E ℓ U d S hC h hd ht hS Q hu hX
  refine ⟨R, hR, ?_⟩
  intro φ g hφ hslab hg hspeed
  have hpair (t : ℝ) (ht' : t ∈ Ioo 0 T) (x : V) (u w : TangentSpace II x) :
      localDdc (fun y => (1 - t / T) * (H x y - 0) +
        t / T * (K x y - (0 + T * 0)) + φ t y) x u (J x w) = (g t).inner x u w := by
    simp only [mul_zero, add_zero, sub_zero]
    exact klt_levi_pair ha hb (hg t ht').1 (hg t ht').2 x u w
  refine ⟨hφ, hslab, ?_, Q, E, ℓ, U, d, C, a, S, hC, ?_, hℓ, hd, ht, ?_, hu, ?_, hX, hM⟩
  · intro t htime x u hne
    exact lt_of_lt_of_eq ((g t).pos x u hne) (hpair t htime x u u).symm
  · intro j
    refine ⟨(hw j).1, ?_⟩
    intro q hq hj
    obtain ⟨hp, b, hloc⟩ := (hw j).2 q hq hj
    refine ⟨hp, b, fun _ => 0, fun _ => 0, ?_⟩
    filter_upwards [hloc] with w hw'
    exact ⟨hw'.1, contDiffAt_const, contDiffAt_const,
      fun q' hq' hj' hw'' => ⟨hw'.2 q' hq' hj' hw'', rfl, rfl⟩⟩
  · intro v
    refine ⟨m v, (hd _).1, ?_⟩
    intro u w
    simpa only [Function.comp_def, localDdc_const, add_zero] using hχ v u w
  intro v
  obtain ⟨hpos, ⟨c⟩, hchart⟩ := hR v
  obtain ⟨⟨u, hunit, hval⟩, hcoef⟩ := hchart c (m v) (hd _).1
  refine ⟨c.patch, c.mem, c.sections, c.ψ, c.germ, c.nonsingular, m v, (hd _).1,
    u, hunit, hval, ?_⟩
  dsimp only
  intro t htime
  refine ⟨_, hspeed t htime v, ?_⟩
  let b := complexRealBasis E
  have hgram : (Matrix.of fun i j => localDdc (fun y => (1 - t / T) * (H v y - 0) +
      t / T * (K v y - (0 + T * 0)) + φ t y) v (b i) (J v (b j))) =
      MixedTrace.metricGram (g t) v b := by
    ext i j
    exact hpair t htime v (b i) (b j)
  erw [hcoef u hval, hgram]
  exact klt_log_speed E h (g t) v hpos

end MMPCheck
end
