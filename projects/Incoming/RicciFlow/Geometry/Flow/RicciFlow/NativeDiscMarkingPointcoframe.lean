/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgenerators
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # Resolution parameters as a canonical coframe -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

open FCapacityReferenceVolumeRicciProof

/-- In the resolution parameter wedge, the chosen rational canonical
form has coefficient e r. The density on the regular space is specified
in those local parameters whose pullbacks are these germs. -/
def nativeDiscPointCoframe {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y)
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (iV : Ω → V) (χ : Form F V 2) (D : V → ℝ) : Prop :=
  let m := fun y => P y (IsLocalRing.closedPoint ℂ)
  let zV := fun v => rV v (IsLocalRing.closedPoint ℂ)
  let I := Fin (Module.finrank ℂ F)
  ∃ (E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F) (ℓ : ℕ)
      (K : AlgebraicCycle M ℤ) (U : X → X.Opens) (d : X → X.functionField),
    0 < ℓ ∧
    (∀ j, j ∈ U j ∧ d j ≠ 0) ∧
    (∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x) ∧
  ∀ e : X.functionField →+* M.functionField,
    (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
      e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
        algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) →
    (∀ x : M, Order.coheight x = 1 →
      (ℓ : ℝ) * K x = (Scheme.ord (X := M) (e (d (p₀ x))) x : ℝ) +
        ℓ * ∑ i, Set.indicator {z i} (fun _ => α i) x) ∧
  ∀ p : Y, ∃ (L : M.Opens) (r : X.functionField) (j : X)
      (G : Y → ℝ) (H : V → ℝ) (b : I → Γ(M, L)) (hp : m p ∈ L),
      L ≤ p₀ ⁻¹ᵁ U j ∧ r ≠ 0 ∧
      IsLocalRing.maximalIdeal (M.presheaf.stalk (m p)) =
        Ideal.span (Set.range fun i => M.presheaf.germ L (m p) hp (b i)) ∧
      (∀ x ∈ L, Order.coheight x = 1 → Scheme.ord (X := M) (e r) x = K x) ∧
      (∀ hp : p ∈ Ω, let v := iV ⟨p, hp⟩
        (∀ᶠ y in 𝓝 v, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ H y) ∧
        ∀ u w : TangentSpace 𝓘(ℝ, F) v, χ v ![u, w] = 2 * localDdc H v u w) ∧
      ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ G y ∧
        ∀ hy' : y ∈ Ω, let x : Ω := ⟨y, hy'⟩
          H (iV x) = G y ∧
          ∀ (hy : m y ∈ L) (W : X.Opens) (hW : p₀ (m y) ∈ W)
            (s : I → Γ(X, W)) (ψ : V → I → ℂ),
            (∀ l, p₀.stalkMap (m y) (X.presheaf.germ W _ hW (s l)) =
              M.presheaf.germ L (m y) hy (b l)) →
            (∀ᶠ v in 𝓝 (iV x), ∃ hv : zV v ∈ W, ∀ l, ψ v l =
              nativeDiscPointEvaluation (rV v) (X.presheaf.germ W (zV v) hv (s l))) →
            ∀ u : X.presheaf.stalk (p₀ (m y)), IsUnit u →
            algebraMap (X.presheaf.stalk (p₀ (m y))) X.functionField u = r ^ ℓ / d j →
            let A := (Pi.basisFun ℂ I).det.compLinearMap
              (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, I → ℂ) ψ (iV x) : F →L[ℂ] (I → ℂ)).toLinearMap
            let σ := nativeDiscPointEvaluation (P y ≫ p₀) u
            D (iV x) = Real.exp (H (iV x)) * (‖σ * A E ^ ℓ‖ ^ 2) ^ (1 / (ℓ : ℝ))

/-- Construct a holomorphic resolution frame, descend the parameters
on the actual isomorphism open and prove regularity of both ratios. -/
def nativeDiscMarkingPointcoframeContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M] {X : Scheme.{0}} [IsIntegral X]
    (p₀ : M ⟶ X) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ) (D₀ : δ → M.Opens),
    let m := fun y => P y (IsLocalRing.closedPoint ℂ)
    let ε := fun y => nativeDiscPointEvaluation (P y)
    let Ω := nativeDiscPointDomain p₀ m
    ∀ {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X)) (iV : Ω → V) (χ : Form F V 2) (D : V → ℝ),
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    (∀ t : M, (∀ l, t ∈ D₀ l) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
    (∀ i, Order.coheight (z i) = 1 ∧ (D₀ i : Set M) = (closure {z i})ᶜ) →
    nativeDiscPointSections F m ε →
    (∀ p, nativeDiscPointParameters m ε (chartAt F p) (chartAt F p p)) →
    (∀ a : ℂ, ∃ c : Γ(M, ⊤), ∀ y, ε y (M.presheaf.germ ⊤ (m y) (by simp) c) = a) →
    (∀ x, rV (iV x) = P x.val ≫ p₀) →
    nativeDiscPointSections F (fun v => rV v (IsLocalRing.closedPoint ℂ))
      (fun v => nativeDiscPointEvaluation (rV v)) →
    nativeDiscPointCoframe p₀ F P z α Ω rV iV χ D →
    nativeDiscPointGenerators p₀ F P z α Ω rV iV χ D

open private transition_order from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdivisor
open private quotient_ord from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcartier
open private coefficient_section from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurvature
open private original_iso from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse
open private center_inter local_kernel from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointparameters
open private stalk_rank from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalk
open private complete_rows from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointaxes
open private frame_center from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointwedge

variable {M X : Scheme.{0}} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V]

private lemma coframe_lift (p : M ⟶ X) (y : M) [IsIso (p.stalkMap y)]
    {n : ℕ} (L : M.Opens) (hy : y ∈ L) (b : Fin n → Γ(M, L)) :
    ∃ (W : X.Opens) (hW : p y ∈ W) (s : Fin n → Γ(X, W)),
      ∀ l, p.stalkMap y (X.presheaf.germ W _ hW (s l)) = M.presheaf.germ L y hy (b l) := by
  choose d hd using fun l => (ConcreteCategory.bijective_of_isIso (p.stalkMap y)).surjective
    (M.presheaf.germ L y hy (b l))
  choose U hu t he using fun l => X.presheaf.exists_germ_eq (d l)
  let W := ⨅ i, U i
  have hw : p y ∈ W := center_inter U hu
  let j (i) : W ⟶ U i := homOfLE (iInf_le U i)
  refine ⟨W, hw, fun i => X.presheaf.map (j i).op (t i), fun i => ?_⟩
  rw [X.presheaf.germ_res_apply, he i, hd i]

private lemma coframe_represent {m : Y → M} {ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ}
    (hm : Continuous m) (p : M ⟶ X) (Ω : TopologicalSpace.Opens Y) (x : Ω)
    {n : ℕ} (L : M.Opens) (hy : m x.val ∈ L) (b : Fin n → Γ(M, L))
    (W : X.Opens) (hW : p (m x.val) ∈ W) (s : Fin n → Γ(X, W))
    (he : ∀ l, p.stalkMap (m x.val) (X.presheaf.germ W _ hW (s l)) =
      M.presheaf.germ L (m x.val) hy (b l))
    (g : Y → Γ(M, L) →+* ℂ)
    (hg : ∀ y (h : m y ∈ L) a, g y a = ε y (M.presheaf.germ L (m y) h a)) :
    ∀ᶠ t in 𝓝 x, ∃ ht : m t.val ∈ p ⁻¹ᵁ W, ∀ l, g t.val (b l) =
      ε t.val (M.presheaf.germ _ (m t.val) ht (p.app W (s l))) := by
  have hh (l) := he l
  simp_rw [p.germ_stalkMap_apply] at hh
  choose U hu i j h using fun l => M.presheaf.germ_eq (m x.val) hW hy (p.app W (s l)) (b l) (hh l)
  have ht : ContinuousAt (m ∘ (Subtype.val : Ω → Y)) x :=
    (hm.comp continuous_subtype_val).continuousAt
  filter_upwards [ht.eventually ((p ⁻¹ᵁ W).isOpen.eventually_mem hW),
    ht.eventually ((⨅ l, U l : M.Opens).isOpen.eventually_mem (center_inter U hu))] with y hy' hyU
  refine ⟨hy', fun l => ?_⟩
  have hv : m y.val ∈ U l := (iInf_le U l) hyU
  have ht' := congrArg (M.presheaf.germ (U l) (m y.val) hv) (h l)
  rw [M.presheaf.germ_res_apply, M.presheaf.germ_res_apply] at ht'
  exact (hg _ ((j l).le hv) _).trans (congrArg (ε y.val) ht'.symm)

private lemma coframe_unit [IsIntegral M] [IsIntegral X] (p : M ⟶ X)
    (e : X.functionField →+* M.functionField)
    (he : ∀ x : M, ∀ a : X.presheaf.stalk (p x),
      e (algebraMap (X.presheaf.stalk (p x)) X.functionField a) =
        algebraMap (M.presheaf.stalk x) M.functionField (p.stalkMap x a))
    (x : M) [IsIso (p.stalkMap x)] (r : X.functionField)
    (a : M.presheaf.stalk x) (ha : IsUnit a)
    (h : algebraMap (M.presheaf.stalk x) M.functionField a = e r) :
    ∃ u : X.presheaf.stalk (p x), IsUnit u ∧
      algebraMap (X.presheaf.stalk (p x)) X.functionField u = r := by
  obtain ⟨u, hu⟩ := (ConcreteCategory.bijective_of_isIso (p.stalkMap x)).surjective a
  refine ⟨u, ?_, e.injective ?_⟩
  · rw [← isUnit_map_iff (p.stalkMap x).hom]
    exact hu.symm ▸ ha
  · rw [he, hu, h]

variable [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]

local notation "IC" => 𝓘(ℂ, F)
local notation "VC" n => 𝓘(ℂ, Fin n → ℂ)

private lemma coframe_restrict {Ω : TopologicalSpace.Opens Y} (x : Ω) {n : ℕ}
    (Z : Y → Fin n → ℂ) (h : ContMDiffAt IC (VC n) ∞ Z x.val) :
    (mfderiv IC (VC n) (Z ∘ Subtype.val : Ω → Fin n → ℂ) x : F →L[ℂ] (Fin n → ℂ)) =
      mfderiv IC (VC n) Z x.val := by
  have hv : ContMDiff IC IC ∞ (Subtype.val : Ω → Y) := contMDiff_subtype_val
  have ht : (mfderiv IC IC (Subtype.val : Ω → Y) x : F →L[ℂ] F) =
      ContinuousLinearMap.id ℂ F := by
    have hc := IsManifold.chart_mem_maximalAtlas (I := IC) (n := ∞) x.val
    have hd := (contMDiffAt_of_mem_maximalAtlas hc (mem_chart_source F x.val))
    have he := mfderiv_comp x (hd.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))
    have hk : (mfderiv IC IC (chartAt F x) x : F →L[ℂ] F) = ContinuousLinearMap.id ℂ F :=
      mfderiv_extChartAt_self (I := IC) (x := x)
    have hl : (mfderiv IC IC (chartAt F x.val) x.val : F →L[ℂ] F) =
        ContinuousLinearMap.id ℂ F := mfderiv_extChartAt_self (I := IC) (x := x.val)
    ext v
    have h₁ : (mfderiv IC IC (chartAt F x.val) x.val : F →L[ℂ] F)
        ((mfderiv IC IC (Subtype.val : Ω → Y) x : F →L[ℂ] F) v) = v :=
      (DFunLike.congr_fun he v).symm.trans (DFunLike.congr_fun hk v)
    exact (DFunLike.congr_fun hl _).symm.trans h₁
  rw [mfderiv_comp x (h.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))]
  ext v
  exact congrArg (mfderiv IC (VC n) Z x.val) (DFunLike.congr_fun ht v)

open scoped Matrix.Norms.Elementwise

private lemma coframe_chart {n : ℕ} (E : Module.Basis (Fin n) ℂ F)
    (Z : Y → Fin n → ℂ) (p : Y) (h : ∀ᶠ y in 𝓝 p, ContMDiffAt IC (VC n) ∞ Z y) :
    let c := chartAt F p
    let B := fun y => (Pi.basisFun ℂ (Fin n)).det.compLinearMap
      (mfderiv IC (VC n) Z y : F →L[ℂ] (Fin n → ℂ)).toLinearMap
    let b := fun w => B (c.symm w) ((mfderiv IC IC c.symm w : F →L[ℂ] F) ∘ E)
    (mfderiv IC (VC n) Z p : F →L[ℂ] (Fin n → ℂ)) =
      fderiv ℂ (Z ∘ c.symm) (c p) ∧ ∀ᶠ w in 𝓝 (c p), ContDiffAt ℂ ∞ b w := by
  intro c B b
  have hp := mem_chart_source F p
  have he := c.left_inv hp
  have hc := IsManifold.chart_mem_maximalAtlas (I := IC) (n := ∞) p
  have ht : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
    simpa only [he] using (c.continuousAt_symm (c.map_source hp)).tendsto
  have hr : ∀ᶠ w in 𝓝 (c p),
      ContDiffAt ℂ ∞ (Z ∘ c.symm) w ∧
        fderiv ℂ (Z ∘ c.symm) w =
          (mfderiv IC (VC n) Z (c.symm w) : F →L[ℂ] (Fin n → ℂ)).comp
            (mfderiv IC IC c.symm w : F →L[ℂ] F) := by
    filter_upwards [ht.eventually h, c.open_target.eventually_mem (c.map_source hp)] with w hw hw'
    have hd := (contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt (c.open_target.mem_nhds hw')
    refine ⟨contMDiffAt_iff_contDiffAt.mp (hw.comp w hd), ?_⟩
    have hh := mfderiv_comp w (hw.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hh
    exact hh
  constructor
  · have hh : (mfderiv IC IC c.symm (c p) : F →L[ℂ] F) = ContinuousLinearMap.id ℂ F :=
      frame_center p
    rw [hr.self_of_nhds.2, hh, he]
    rfl
  let K := fun w => Matrix.of (fun i => fderiv ℂ (Z ∘ c.symm) w (E i))
  filter_upwards [hr.eventually_nhds] with w hw
  have hK : ContDiffAt ℂ ∞ K w := by
    refine contDiffAt_pi.mpr fun i => ?_
    exact (hw.self_of_nhds.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  apply ((Matrix.contDiff_det (𝕜 := ℂ) (n := ∞)).contDiffAt.comp w hK).congr_of_eventuallyEq
  filter_upwards [hw] with u hu
  change b u = (K u).det
  unfold b B K
  rw [hu.2]
  exact Pi.basisFun_det_apply _

private lemma coframe_rank [FiniteDimensional ℂ F] {n : ℕ} (hn : Module.finrank ℂ F = n)
    (Z : F → Fin n → ℂ) (z : F) (hd : DifferentiableAt ℂ Z z)
    (hi : LinearIndependent ℂ fun i =>
      (fderiv ℂ (fun y => Z y i) z).toLinearMap) :
    (Pi.basisFun ℂ (Fin n)).det.compLinearMap (fderiv ℂ Z z).toLinearMap ≠ 0 := by
  obtain ⟨D, j, hj, hD⟩ := complete_rows hn (fun i => fderiv ℂ (fun y => Z y i) z) hi
  have inj : Function.Injective (fderiv ℂ Z z).toLinearMap := by
    intro v w hv
    apply D.injective
    ext l
    obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.mp hj) l
    have hh := fderiv_apply hd i
    have he := (hD i).trans hh
    exact (DFunLike.congr_fun he v).trans ((congrFun hv i).trans (DFunLike.congr_fun he w).symm)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℂ Z z).toLinearMap) (by simp [hn])).mp inj
  choose t ht using fun i => hs (Pi.basisFun ℂ (Fin n) i)
  have h : (fun i => (fderiv ℂ Z z).toLinearMap (t i)) = Pi.basisFun ℂ (Fin n) := funext ht
  intro he
  have h' := DFunLike.congr_fun he t
  rw [AlternatingMap.compLinearMap_apply, h, Module.Basis.det_self, AlternatingMap.zero_apply] at h'
  exact one_ne_zero h'

/-- Take the actual parameter differential and work with its determinant
in the chart. Off the exceptional set the same functions descend, and
the discrepancy gives a unit before evaluating the regular density. -/
theorem native_disc_marking_pointcoframe : nativeDiscMarkingPointcoframeContract := by
  intro M _ _ X _ p₀ F _ _ _ Y _ _ _ P δ _ z α D₀ m ε Ω V _ _ _ rV iV χ D
    hnorm hD hd hs hp hc hi hV hg
  let I := Fin (Module.finrank ℂ F)
  obtain ⟨E, ℓ, K, U, d, hℓ, hu, ht, h⟩ := hg
  refine ⟨E, ℓ, K, U, d, hℓ, hu, ht, ?_⟩
  intro e he
  obtain ⟨hdisc, hf⟩ := h e he
  refine ⟨hdisc, ?_⟩
  intro p
  obtain ⟨L, r, j, G, H, b, hl, hL, hr, hm, hk, hχ, hw⟩ := hf p
  have hne := (map_ne_zero_iff e e.injective).mpr hr
  have hde := (map_ne_zero_iff e e.injective).mpr (hu j).2
  have ho (y : M) (hy : y ∈ L) (hy' : Order.coheight y = 1) (hn : ∀ i, y ≠ z i) :
      Scheme.ord (X := M) ((e r) ^ ℓ / e (d j)) y = 0 := by
    apply quotient_ord _ _ hne hde y ℓ
    obtain ⟨a, ha, heq⟩ := ht j (p₀ y) (hL hy)
    rw [hk y hy hy', transition_order p₀ e he y hy' _ _ (hu (p₀ y)).2 a ha heq]
    have h' := hdisc y hy'
    have hzero : ∑ i, Set.indicator {z i} (fun _ => α i) y = 0 := by
      apply Finset.sum_eq_zero
      exact fun i _ => Set.indicator_of_notMem (show y ∉ ({z i} : Set M) from hn i) _
    rw [hzero, mul_zero, add_zero] at h'
    exact_mod_cast h'
  obtain ⟨g, -, hg'⟩ := hs.1.2 L p hl
  let Z := fun y i => g y (b i)
  let B : Y → F [⋀^I]→ₗ[ℂ] ℂ := fun y => (Pi.basisFun ℂ I).det.compLinearMap
    (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, I → ℂ) Z y : F →L[ℂ] (I → ℂ)).toLinearMap
  have hz (y) (hy : m y ∈ L) : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, I → ℂ) ∞ Z y :=
    contMDiffAt_pi_space.mpr fun i =>
      hs.2 L y hy (b i) _ (Eventually.of_forall fun t h' => hg' t h' _)
  have hn := hs.1.1.continuousAt.eventually (L.isOpen.eventually_mem hl)
  obtain ⟨hder, hb⟩ := coframe_chart E Z p (hn.mono hz)
  refine ⟨L, e r, j, G, H, B, hl, hL hl, hne, hk, ?_, hb, hχ, ?_⟩
  · have : IsLocalHom (ε p) := Scheme.isLocalHom_stalkClosedPointTo' (P p)
    have ha := stalk_rank rfl hs p (hp p) hc L hl b ((local_kernel (ε p)).trans hm) g hg'
    let c := chartAt F p
    have hz' : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, I → ℂ) ∞ Z (c.symm (c p)) := by
      rw [c.left_inv (mem_chart_source F p)]
      exact hz p hl
    have hsm' : ContDiffAt ℂ ∞ (Z ∘ c.symm) (c p) :=
      contMDiffAt_iff_contDiffAt.mp (hz'.comp (c p)
        ((contMDiffOn_symm_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, F)) (n := ∞) p)).contMDiffAt
            (c.open_target.mem_nhds (mem_chart_target F p))))
    unfold B
    rw [hder]
    exact coframe_rank rfl _ _ (hsm'.differentiableAt (by simp)) ha
  filter_upwards [hw, hn] with y hy hyL
  refine ⟨hy.1, ?_⟩
  intro hy' x
  obtain ⟨hH, hframe⟩ := hy.2 hy'
  refine ⟨hH, ?_⟩
  obtain ⟨O, hx, hO⟩ : ∃ O : X.Opens, p₀ (m y) ∈ O ∧ IsIso (p₀ ∣_ O) :=
    interior_subset (s := {t | ∃ O : X.Opens, p₀ (m t) ∈ O ∧ IsIso (p₀ ∣_ O)}) hy'
  have : IsIso (p₀.stalkMap (m y)) := original_iso p₀ O ⟨m y, hx⟩
  obtain ⟨N, hN, a, ha, ha'⟩ := coefficient_section p₀ hnorm D₀ hD z hd (m y)
    ((hD _).mpr ⟨O, hx, hO⟩) L hyL _ (div_ne_zero (pow_ne_zero ℓ hne) hde) ho
  obtain ⟨u, hunit, hu'⟩ := coframe_unit p₀ e he (m y) (r ^ ℓ / d j)
    (M.presheaf.germ N _ hN a) (ha.map (M.presheaf.germ N _ hN).hom)
    (by rw [map_div₀, map_pow]; exact ha' _ hN)
  obtain ⟨W, hW, s, heq⟩ := coframe_lift p₀ (m y) L hyL b
  have hW' : rV (iV x) (IsLocalRing.closedPoint ℂ) ∈ W := by rw [hi x]; exact hW
  obtain ⟨g', -, hval⟩ := hV.1.2 W _ hW'
  let ψ := fun v i => g' v (s i)
  have hψ : ∀ᶠ v in 𝓝 (iV x), ∃ hv : rV v (IsLocalRing.closedPoint ℂ) ∈ W, ∀ l, ψ v l =
      nativeDiscPointEvaluation (rV v) (X.presheaf.germ W _ hv (s l)) := by
    filter_upwards [hV.1.1.continuousAt.eventually (W.isOpen.eventually_mem hW')] with v hv
    exact ⟨hv, fun l => hval v hv (s l)⟩
  refine ⟨W, s, ψ, Z ∘ Subtype.val, r, u, 1, hu', ?_, hψ,
    coframe_represent hs.1.1 p₀ Ω x L hyL b W hW s heq g hg', ?_⟩
  · rw [map_one, div_self hne]
  · refine ⟨hframe hyL W hW s ψ heq hψ u hunit hu', ?_⟩
    rw [map_one, one_smul, coframe_restrict x Z (hz y hyL)]
    rfl

end DifferentialGeometry.PDE.RicciFlow
end
