/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdomain

/-! # Squared norms of the reduced exceptional equations -/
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

/-- The original discrepancy, local crossing parameters and metric in the canonical
frame. No auxiliary Hermitian metrics on the separate exceptional primes are supplied. -/
def nativeDiscPointCanonical {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (n : ℕ) {δ : Type*} [Fintype δ] (D₀ : δ → M.Opens) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y) (W : Ω → ℝ) (χ : Form F Ω 2) : Prop :=
  ∃ (ℓ : ℕ) (z : δ → M) (K : AlgebraicCycle M ℤ) (U : X → X.Opens) (d : X → X.functionField),
    0 < ℓ ∧ Function.Injective z ∧
    (∀ i, Order.coheight (z i) = 1 ∧ (D₀ i : Set M) = (closure {z i})ᶜ) ∧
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
  ∀ p : Y, ∃ (t : Fin n → M.presheaf.stalk (m p)) (k : δ → Fin n),
    IsLocalRing.maximalIdeal (M.presheaf.stalk (m p)) = Ideal.span (Set.range t) ∧
    Set.InjOn k {i | z i ⤳ m p} ∧
    (∀ i, ∀ hi : z i ⤳ m p, Ideal.comap (M.presheaf.stalkSpecializes hi).hom
      (IsLocalRing.maximalIdeal (M.presheaf.stalk (z i))) = Ideal.span {t (k i)}) ∧
    ∃ (L : M.Opens) (f : M.functionField) (j : X) (A C : Y → ℝ) (b : Y → ℂ),
      m p ∈ L ∧ p₀ (m p) ∈ U j ∧ f ≠ 0 ∧
      (∀ x ∈ L, Order.coheight x = 1 → Scheme.ord (X := M) f x = K x) ∧
      (∀ hp : p ∈ Ω, let x : Ω := ⟨p, hp⟩
        let R := fun z => ((extChartAt 𝓘(ℝ, F) x).symm z).val
        let G := fun z => Real.log (A (R z)) - (1 / (ℓ : ℝ)) * Real.log (C (R z))
        ∀ u w : TangentSpace 𝓘(ℝ, F) x,
          χ x ![u, w] = 2 * modelDdc G (extChartAt 𝓘(ℝ, F) x x) u w) ∧
      ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ A y ∧ 0 < A y ∧
        ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ C y ∧ 0 < C y ∧
        ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ b y ∧ b y ≠ 0 ∧
        ∀ hy' : y ∈ Ω, ∀ a : M.presheaf.stalk (m y),
          algebraMap (M.presheaf.stalk (m y)) M.functionField a = f ^ ℓ / e (d j) →
          W ⟨y, hy'⟩ * ((n.factorial : ℝ) * chartDensity h p y) =
            A y * (‖ε y a * b y ^ ℓ‖ ^ 2 / C y) ^ (1 / (ℓ : ℝ))

/-- Construct smooth squared norms from the reduced prime germs, normalized as in
the logarithmic estimates. The same W occurs before and after the construction. -/
def nativeDiscMarkingPointradiiContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M] [JacobsonSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [T2Space Y] [CompactSpace Y] (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
    (n : ℕ) {δ : Type*} [Fintype δ] (D₀ : δ → M.Opens) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y) (W : Ω → ℝ) (χ : Form F Ω 2)
    {X : Scheme.{0}} [IsIntegral X] (p : M ⟶ X),
    (∀ t : M, (∀ i, t ∈ D₀ i) ↔ ∃ U : X.Opens, p t ∈ U ∧ IsIso (p ∣_ U)) →
    (∀ t : M, IsClosed {t} → t ∈ Set.range m) →
    nativeDiscPointSections F m ε →
    nativeDiscPointCanonical p F h m ε n D₀ α Ω W χ →
    ∃ r : Y → δ → ℝ, (∀ i, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun y => r y i)) ∧
      (∀ y i, 0 ≤ r y i ∧ r y i ≤ Real.exp (-2) ∧ (0 < r y i ↔ m y ∈ D₀ i)) ∧
      nativeDiscPointCurvature p F h m ε n D₀ r α Ω W χ

open private field_on_stalks from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdivisor
open private contracted_ideal from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointparameters
open private clear_equalities restricted_prime from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointshrink
open private point_complement from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointrational
open private change_radius from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointunits
open private section_weight from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointprime

variable {M : Scheme.{0}}

private def defines_branch (z x : M) (a : M.presheaf.stalk x) : Prop :=
  (∀ hi : z ⤳ x, Ideal.comap (M.presheaf.stalkSpecializes hi).hom
    (IsLocalRing.maximalIdeal (M.presheaf.stalk z)) = Ideal.span {a}) ∧
  (¬ z ⤳ x → IsUnit a)

private lemma compare_branch [IsIntegral M] {z x : M} {a b : M.presheaf.stalk x}
    (ha : defines_branch z x a) (hb : defines_branch z x b) : Associated a b := by
  by_cases h : z ⤳ x
  · exact Ideal.span_singleton_eq_span_singleton.mp ((ha.1 h).symm.trans (hb.1 h))
  exact (associated_one_iff_isUnit.mpr (ha.2 h)).trans
    (associated_one_iff_isUnit.mpr (hb.2 h)).symm

private lemma branch_equation [IsLocallyNoetherian M] (z x : M)
    (hp : ∀ hi : z ⤳ x, ∃ a : M.presheaf.stalk x,
      Ideal.comap (M.presheaf.stalkSpecializes hi).hom
        (IsLocalRing.maximalIdeal (M.presheaf.stalk z)) = Ideal.span {a}) :
    ∃ (R : M.Opens) (_ : x ∈ R) (s : Γ(M, R)),
      ∀ y, ∀ hy : y ∈ R, defines_branch z y (M.presheaf.germ R y hy s) := by
  by_cases h : z ⤳ x
  case neg =>
    let R : M.Opens := ⟨(closure {z})ᶜ, isClosed_closure.isOpen_compl⟩
    refine ⟨R, fun hx => h (specializes_iff_mem_closure.mpr hx), 1, fun y hy => ?_⟩
    exact ⟨fun h' => (hy (specializes_iff_mem_closure.mp h')).elim,
      fun _ => by rw [map_one]; exact isUnit_one⟩
  obtain ⟨a, ha⟩ := hp h
  obtain ⟨B, hx, b, hb⟩ := M.presheaf.exists_germ_eq a
  obtain ⟨V, hV, hv, hle⟩ := exists_isAffineOpen_mem_and_subset hx
  let s := M.presheaf.map (homOfLE (show V ≤ B from hle)).op b
  have hs : M.presheaf.germ V x hv s = a :=
    (M.presheaf.germ_res_apply (homOfLE (show V ≤ B from hle)) x hv b).trans hb
  let w : V := ⟨x, hv⟩
  let t : V := ⟨z, h.mem_open V.isOpen hv⟩
  let P := (hV.primeIdealOf t).asIdeal
  let Q : Ideal Γ(M, V) := Ideal.span {s}
  have : IsNoetherianRing Γ(M, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let := M.presheaf.algebra_section_stalk w
  have := hV.isLocalization_stalk w
  have he : P.map (algebraMap Γ(M, V) (M.presheaf.stalk x)) =
      Q.map (algebraMap Γ(M, V) (M.presheaf.stalk x)) := by
    rw [show Q = Ideal.span {s} from rfl, Ideal.map_span, Set.image_singleton]
    exact (contracted_ideal hV t w h).trans (by rw [ha, ← hs]; rfl)
  obtain ⟨d, hd, hpres⟩ := clear_equalities (hV.primeIdealOf w).asIdeal.primeCompl
    (M.presheaf.stalk x) (fun _ : Unit => P) (fun _ => Q) (fun _ => he)
  let R := M.basicOpen d
  have hr : x ∈ R := ((native_disc_scheme_graph (𝟙 M)).1 V hV w d).mpr hd
  have hz := h.mem_open R.isOpen hr
  have hR : IsAffineOpen R := hV.basicOpen d
  let f := algebraMap Γ(M, V) Γ(M, R)
  have := hV.isLocalization_basicOpen d
  have hu : IsUnit (f d) := IsLocalization.Away.algebraMap_isUnit d
  have hP : (hR.primeIdealOf ⟨z, hz⟩).asIdeal = Ideal.span {f s} := by
    rw [restricted_prime hV d]
    change P.map f = _
    rw [hpres _ f hu (), show Q = Ideal.span {s} from rfl, Ideal.map_span, Set.image_singleton]
  refine ⟨R, hr, f s, fun y hy => ⟨fun h' => ?_, fun hn => ?_⟩⟩
  · rw [← contracted_ideal hR ⟨z, hz⟩ ⟨y, hy⟩ h', hP, Ideal.map_span, Set.image_singleton]
  exact (M.mem_basicOpen (f s) y hy).mp ((point_complement hR ⟨z, hz⟩ ⟨y, hy⟩ _ hP).mp
    (fun hy' => hn (specializes_iff_mem_closure.mpr hy')))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]

local notation "II" => 𝓘(ℝ, F)

private lemma glue_weights [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [T2Space Y] [CompactSpace Y] (V : Y → Set Y) (ho : ∀ p, IsOpen (V p))
    (hx : ∀ p, p ∈ V p) (v : Y → Y → ℝ)
    (hc : ∀ p, ContMDiffAt II 𝓘(ℝ) ∞ (v p) p) (hn : ∀ p, 0 ≤ v p p)
    (he : ∀ p q, p ∈ V q → ∃ H : Y → ℝ, ∀ᶠ y in 𝓝 p,
      ContMDiffAt II 𝓘(ℝ) ∞ H y ∧ 0 < H y ∧ v q y = H y * v p y) :
    ∃ r : Y → ℝ, ContMDiff II 𝓘(ℝ) ∞ r ∧ (∀ y, 0 ≤ r y ∧ r y ≤ Real.exp (-2)) ∧
      ∀ p, ∃ H : Y → ℝ, ∀ᶠ y in 𝓝 p,
        ContMDiffAt II 𝓘(ℝ) ∞ H y ∧ 0 < H y ∧ r y = H y * v p y := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V ho
    (fun p _ => mem_iUnion.mpr ⟨p, hx p⟩)
  have hcov : univ ⊆ ⋃ i : t, V i.val := by
    intro x hu
    obtain ⟨p, hp, hy⟩ := mem_iUnion₂.mp (ht hu)
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hy⟩
  obtain ⟨w, hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate II
    isClosed_univ (fun i : t => V i.val) (fun i => ho _) hcov
  let g := fun x => ∑ i : t, w i x * v i.val x
  have hloc (p : Y) : ∃ H : Y → ℝ, ∀ᶠ y in 𝓝 p,
      ContMDiffAt II 𝓘(ℝ) ∞ H y ∧ 0 < H y ∧ g y = H y * v p y := by
    have hterm (i : t) : ∃ B : Y → ℝ, ∀ᶠ y in 𝓝 p,
        ContMDiffAt II 𝓘(ℝ) ∞ B y ∧ 0 < B y ∧
        w i y * v i.val y = w i y * B y * v p y := by
      by_cases hi : p ∈ tsupport (w i)
      · obtain ⟨B, hB⟩ := he p i.val (hw i hi)
        refine ⟨B, ?_⟩
        filter_upwards [hB] with y hy
        exact ⟨hy.1, hy.2.1, by rw [hy.2.2, mul_assoc]⟩
      refine ⟨fun _ => 1, ?_⟩
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hi] with y hy
      exact ⟨contMDiffAt_const, one_pos, by simp [hy]⟩
    choose B hB using hterm
    refine ⟨fun x => ∑ i : t, w i x * B i x, ?_⟩
    filter_upwards [eventually_all.mpr hB] with y hy
    refine ⟨ContMDiffAt.sum fun i _ => ((w i).contMDiff y).mul (hy i).1, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := w.exists_pos_of_mem (mem_univ y)
      exact Finset.sum_pos' (fun j _ => mul_nonneg (w.nonneg j y) (hy j).2.1.le)
        ⟨i, Finset.mem_univ _, mul_pos hi (hy i).2.1⟩
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (hy i).2.2
  have hg : ContMDiff II 𝓘(ℝ) ∞ g := by
    intro p
    obtain ⟨H, hH⟩ := hloc p
    exact (hH.self_of_nhds.1.mul (hc p)).congr_of_eventuallyEq (hH.mono fun _ h => h.2.2)
  have hg₀ (p : Y) : 0 ≤ g p := by
    obtain ⟨H, hH⟩ := hloc p
    rw [hH.self_of_nhds.2.2]
    exact mul_nonneg hH.self_of_nhds.2.1.le (hn p)
  let D := fun x => Real.exp (-2) / (1 + g x)
  have hd (x : Y) : 0 < 1 + g x := add_pos_of_pos_of_nonneg one_pos (hg₀ x)
  have hD (x : Y) : 0 < D x := div_pos (Real.exp_pos _) (hd x)
  have hs : ContMDiff II 𝓘(ℝ) ∞ D :=
    contMDiff_const.div₀ (contMDiff_const.add hg) (fun x => (hd x).ne')
  refine ⟨fun y => D y * g y, hs.mul hg, fun y => ⟨mul_nonneg (hD y).le (hg₀ y), ?_⟩, ?_⟩
  · calc
      _ ≤ D y * (1 + g y) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left one_pos.le)
        (hD y).le
      _ = _ := div_mul_cancel₀ _ (hd y).ne'
  intro p
  obtain ⟨H, hH⟩ := hloc p
  refine ⟨fun y => D y * H y, ?_⟩
  filter_upwards [hH] with y hy
  exact ⟨(hs y).mul hy.1, mul_pos (hD y) hy.2.1, by rw [hy.2.2, mul_assoc]⟩

private lemma build_radius [IsIntegral M] [IsLocallyNoetherian M] [FiniteDimensional ℂ F]
    [IsManifold 𝓘(ℂ, F) ∞ Y] [T2Space Y] [CompactSpace Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
    (hs : nativeDiscPointSections F m ε) (z : M) (D : M.Opens)
    (hd : (D : Set M) = (closure {z})ᶜ)
    (hp : ∀ p, ∀ hi : z ⤳ m p, ∃ a : M.presheaf.stalk (m p),
      Ideal.comap (M.presheaf.stalkSpecializes hi).hom
        (IsLocalRing.maximalIdeal (M.presheaf.stalk z)) = Ideal.span {a}) :
    ∃ r : Y → ℝ, ContMDiff II 𝓘(ℝ) ∞ r ∧
      (∀ y, 0 ≤ r y ∧ r y ≤ Real.exp (-2) ∧ (0 < r y ↔ m y ∈ D)) ∧
      ∀ p, ∃ (R : M.Opens) (hx : m p ∈ R) (s : Γ(M, R)) (H : Y → ℝ),
        defines_branch z (m p) (M.presheaf.germ R (m p) hx s) ∧
        ∀ᶠ y in 𝓝 p, ContMDiffAt II 𝓘(ℝ) ∞ H y ∧ 0 < H y ∧
          ∀ hy : m y ∈ R, r y = H y * ‖ε y (M.presheaf.germ R (m y) hy s)‖ ^ 2 := by
  choose R hx s ha using fun p => branch_equation z (m p) (hp p)
  choose a _ he using fun p => hs.1.2 (R p) p (hx p)
  let V (p : Y) := m ⁻¹' (R p : Set M)
  let v (p y : Y) := ‖a p y (s p)‖ ^ 2
  have ho (p) : IsOpen (V p) := (R p).isOpen.preimage hs.1.1
  have hv (p y) (hy : m y ∈ R p) :
      v p y = ‖ε y (M.presheaf.germ (R p) (m y) hy (s p))‖ ^ 2 := by
    unfold v
    rw [he p y hy (s p)]
  have hc (p) : ContMDiffAt II 𝓘(ℝ) ∞ (v p) p :=
    section_weight (fun y => a p y (s p)) p (hs.2 (R p) p (hx p) (s p) _
      (Eventually.of_forall fun y hy => he p y hy (s p)))
  have hrel (p q : Y) (hy : p ∈ V q) : ∃ H : Y → ℝ, ∀ᶠ y in 𝓝 p,
      ContMDiffAt II 𝓘(ℝ) ∞ H y ∧ 0 < H y ∧ v q y = H y * v p y := by
    have hu := compare_branch (ha p (m p) (hx p)) (ha q (m p) hy)
    obtain ⟨H, hH⟩ := change_radius hs p (R q) hy (s q) (fun _ => 1) (v q)
      (Eventually.of_forall fun y => ⟨contMDiffAt_const, one_pos, fun h => by
        rw [one_mul, hv q y h]⟩) (R p) (hx p) (s p) hu
    refine ⟨H, ?_⟩
    filter_upwards [hH, (ho p).eventually_mem (show p ∈ V p from hx p)] with y h₁ h₂
    exact ⟨h₁.1, h₁.2.1, by rw [hv p y h₂, h₁.2.2 h₂]⟩
  obtain ⟨r, hr, hb, hl⟩ := glue_weights V ho hx v hc (fun _ => sq_nonneg _) hrel
  refine ⟨r, hr, fun y => ⟨(hb y).1, (hb y).2, ?_⟩, ?_⟩
  · obtain ⟨H, hH⟩ := hl y
    have hy := hH.self_of_nhds
    let b := M.presheaf.germ (R y) (m y) (hx y) (s y)
    have hunit : IsUnit b ↔ m y ∈ D := by
      change IsUnit b ↔ m y ∈ (D : Set M)
      rw [hd, Set.mem_compl_iff, ← specializes_iff_mem_closure]
      refine ⟨fun hu hi => ?_, (ha y (m y) (hx y)).2⟩
      have hm : M.presheaf.stalkSpecializes hi b ∈
          IsLocalRing.maximalIdeal (M.presheaf.stalk z) := by
        change b ∈ Ideal.comap (M.presheaf.stalkSpecializes hi).hom
          (IsLocalRing.maximalIdeal (M.presheaf.stalk z))
        rw [(ha y (m y) (hx y)).1 hi]
        exact Ideal.subset_span (Set.mem_singleton b)
      exact (IsLocalRing.mem_maximalIdeal _).mp hm (hu.map (M.presheaf.stalkSpecializes hi).hom)
    rw [hy.2.2, hv y y (hx y), mul_pos_iff_of_pos_left hy.2.1, sq_pos_iff, norm_ne_zero_iff,
      ← isUnit_iff_ne_zero, isUnit_map_iff]
    exact hunit
  intro p
  obtain ⟨H, hH⟩ := hl p
  refine ⟨R p, hx p, s p, H, ha p _ (hx p), ?_⟩
  filter_upwards [hH] with y hy
  exact ⟨hy.1, hy.2.1, fun h => by rw [hy.2.2, hv p y h]⟩

/-- Spread the parameter equation of each reduced branch to a neighborhood, compare
the equations by units and normalize the glued metric by a smooth positive factor. -/
theorem native_disc_marking_pointradii : nativeDiscMarkingPointradiiContract := by
  intro M _ _ _ F _ _ _ Y _ _ _ _ _ h m ε _ n δ _ D₀ α Ω W χ X _ p hD hc hs hcan
  obtain ⟨ℓ, z, K, U, d, hℓ, hz, hd, hu, ht, H⟩ := hcan
  obtain ⟨-, ⟨O, hO, hi⟩, -⟩ := native_disc_marking_pointdomain p m hs.1.1 hc D₀ z hd hD
  obtain ⟨e, he⟩ := field_on_stalks p O hO hi
  have hp (i : δ) (y : Y) (hi : z i ⤳ m y) : ∃ a : M.presheaf.stalk (m y),
      Ideal.comap (M.presheaf.stalkSpecializes hi).hom
        (IsLocalRing.maximalIdeal (M.presheaf.stalk (z i))) = Ideal.span {a} := by
    obtain ⟨t, k, -, -, hs', -⟩ := (H e he).2 y
    exact ⟨t (k i), hs' i hi⟩
  choose r hr hb hl using fun i => build_radius m ε hs (z i) (D₀ i) (hd i).2 (hp i)
  refine ⟨fun y i => r i y, hr, fun y i => hb i y, ℓ, z, K, U, d, hℓ, hz, hd, hu, ht, ?_, H⟩
  intro i y
  obtain ⟨R, hx, s, B, ha, hw⟩ := hl i y
  exact ⟨R, hx, s, B, ha.1, ha.2, hw⟩

end DifferentialGeometry.PDE.RicciFlow
end
