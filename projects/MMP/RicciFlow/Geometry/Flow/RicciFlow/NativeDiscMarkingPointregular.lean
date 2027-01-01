/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointfull
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # Regular local rings from actual complex parameters -/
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

/-- The resolution stalks at the given complex points and the
source stalks along the comparison locus have the analytic dimension. -/
def nativeDiscPointRegular {M X : Scheme.{0}} (p : M ⟶ X)
    {Y : Type*} [TopologicalSpace Y] (m : Y → M) (n : ℕ) : Prop :=
  (∀ y : Y, ringKrullDim (M.presheaf.stalk (m y)) = n ∧
    IsRegularLocalRing (M.presheaf.stalk (m y))) ∧
  ∀ y : nativeDiscPointDomain p m, ringKrullDim (X.presheaf.stalk (p (m y.val))) = n ∧
    IsRegularLocalRing (X.presheaf.stalk (p (m y.val)))

/-- Derive regularity without assuming smoothness of the algebraic
source or a compatibility axiom for the dimensions. -/
def nativeDiscMarkingPointregularContract : Prop :=
  ∀ {M X : Scheme.{0}} [IsLocallyNoetherian M] (p : M ⟶ X)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
    (n : ℕ), Module.finrank ℂ F = n → nativeDiscPointSections F m ε →
    (∀ y, nativeDiscPointParameters m ε (chartAt F y) (chartAt F y y)) →
    (∀ a : ℂ, ∃ c : Γ(M, ⊤), ∀ y, ε y (M.presheaf.germ ⊤ (m y) (by simp) c) = a) →
    nativeDiscPointDimension m n → nativeDiscPointRegular p m n

open private disc_shift_clear from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenLocal

private lemma regular_zero_product {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f g : F → ℂ) (hf : ContDiffAt ℂ 1 f 0) (hg : ContDiffAt ℂ 1 g 0)
    (he : ∀ᶠ z in 𝓝 (0 : F), f z * g z = 0) :
    (∀ᶠ z in 𝓝 (0 : F), f z = 0) ∨ ∀ᶠ z in 𝓝 (0 : F), g z = 0 := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    (he.and ((hf.eventually (by simp)).and (hg.eventually (by simp))))
  let U := Metric.ball (0 : F) r
  have hu (z : F) (hz : z ∈ U) := h hz
  have hn : U ∈ 𝓝 (0 : F) := Metric.ball_mem_nhds _ hr
  by_cases h₀ : ∀ x ∈ U, f x = 0
  · exact Or.inl (Filter.eventually_of_mem hn h₀)
  push Not at h₀
  obtain ⟨x, hx, hx'⟩ := h₀
  right
  filter_upwards [hn] with y hy
  by_contra hgy
  let L := fun a : ℝ => (((1 : ℝ) : ℂ) + a * Complex.I) • (y - x) + x
  have hl : Continuous L := by unfold L; fun_prop
  have ht : Tendsto L (𝓝[≠] 0) (𝓝 y) := by
    simpa [L] using (hl.continuousWithinAt (x := 0) (s := ({0} : Set ℝ)ᶜ)).tendsto
  have hne := ((hu y hy).2.2.continuousAt.eventually_ne hgy)
  have hc := disc_shift_clear Metric.isOpen_ball (convex_ball _ _) hx hy hx'
    fun z hz => (hu z hz).2.1.differentiableAt (by simp)
  obtain ⟨a, ha, hga⟩ := (hc.and (ht.eventually hne)).exists
  obtain ⟨hz, hfz⟩ := ha 1 (by simp)
  exact hga ((mul_eq_zero.mp (hu (L a) hz).1).resolve_left hfz)

section Slice

variable {n : ℕ}

private def regular_mask (n k : ℕ) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i => if i.val < k then 0 else ContinuousLinearMap.proj i

private lemma regular_mask_apply (k : ℕ) (z : Fin n → ℂ) (i : Fin n) :
    regular_mask n k z i = if i.val < k then 0 else z i := by
  by_cases h : i.val < k <;> simp [regular_mask, h]

private lemma regular_lower {R : Type*} [CommRing R] (f : R → (Fin n → ℂ) → ℂ)
    (h : ∀ a, ContDiffAt ℂ 1 (f a) 0) (h₁ : f 1 0 = 1)
    (hop : ∀ a b, f (a + b) =ᶠ[𝓝 0] f a + f b ∧ f (a * b) =ᶠ[𝓝 0] f a * f b)
    (t : Fin n → R) (ht : ∀ i, f (t i) =ᶠ[𝓝 0] fun z => z i) :
    (n : WithBot ℕ∞) ≤ ringKrullDim R := by
  let L := regular_mask n
  have hL (k : ℕ) : Tendsto (L k) (𝓝 0) (𝓝 0) := by
    simpa using (L k).continuous.continuousAt (x := 0) |>.tendsto
  let P (k : ℕ) : Ideal R :=
    { carrier := {a | ∀ᶠ z in 𝓝 0, f a (L k z) = 0}
      zero_mem' := by
        filter_upwards [(hL k).eventually (hop 0 0).1] with z hz
        simpa using hz.symm
      add_mem' := by
        intro a b ha hb
        filter_upwards [ha, hb, (hL k).eventually (hop a b).1] with z hz hw he
        rw [he, Pi.add_apply, hz, hw, add_zero]
      smul_mem' := by
        intro a b hb
        filter_upwards [hb, (hL k).eventually (hop a b).2] with z hz he
        rw [smul_eq_mul, he, Pi.mul_apply, hz, mul_zero] }
  have hp (k : ℕ) : (P k).IsPrime := by
    constructor
    · intro he
      have h0 : ∀ᶠ z in 𝓝 0, f 1 (L k z) = 0 :=
        show (1 : R) ∈ P k from he.symm ▸ Submodule.mem_top
      simpa [h₁] using h0.self_of_nhds
    intro a b hab
    have hc (a : R) : ContDiffAt ℂ 1 (f a ∘ L k) 0 :=
      (show ContDiffAt ℂ 1 (f a) (L k 0) by simpa using h a).comp _ (L k).contDiff.contDiffAt
    apply regular_zero_product _ _ (hc a) (hc b)
    filter_upwards [hab, (hL k).eventually (hop a b).2] with z hz he
    exact he.symm.trans hz
  let Q : Fin (n + 1) → PrimeSpectrum R := fun i => ⟨P i.val, hp i.val⟩
  have hm : StrictMono Q := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have he (z : Fin n → ℂ) : L i.val (L j.val z) = L j.val z := by
      funext b
      simp only [L, regular_mask_apply]
      split_ifs <;> first | rfl | omega
    apply lt_of_le_not_ge
    · intro a ha
      have ha' : ∀ᶠ z in 𝓝 0, f a (L i.val z) = 0 := ha
      filter_upwards [(hL j.val).eventually ha'] with z hz
      rwa [he] at hz
    intro hji
    let b : Fin n := ⟨i.val, by omega⟩
    have hb : t b ∈ P j.val := by
      filter_upwards [(hL j.val).eventually (ht b)] with z hz
      exact hz.trans (by simp [L, regular_mask_apply, b, hij'])
    have hzero : ∀ᶠ z in 𝓝 0, f (t b) (L i.val z) = 0 := hji hb
    have hz : (fun z : Fin n → ℂ => z b) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hzero, (hL i.val).eventually (ht b)] with z h₁ h₂
      simpa [L, regular_mask_apply, b] using h₂.symm.trans h₁
    have ht' := hz.fderiv_eq (𝕜 := ℂ)
    let d : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj b
    change fderiv ℂ d 0 = _ at ht'
    rw [d.fderiv, fderiv_const_apply] at ht'
    exact one_ne_zero (DFunLike.congr_fun ht' (fun _ => 1))
  exact Order.LTSeries.length_le_krullDim (LTSeries.mk n Q hm)

end Slice

open private stalk_representatives stalk_operations stalk_direction from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalk
open private local_kernel from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointparameters
open private parameters_dim from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdimension
open private original_iso from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse

private lemma regular_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {R : Type*} [CommRing R] {n : ℕ} (hn : Module.finrank ℂ E = n)
    (J : R → E → ℂ) (x : E) (hJ : ∀ a, ContDiffAt ℂ 1 (J a) x) (h₁ : J 1 x = 1)
    (hop : ∀ a b, J (a + b) =ᶠ[𝓝 x] J a + J b ∧ J (a * b) =ᶠ[𝓝 x] J a * J b)
    (t : Fin n → R) (hz : ∀ i, J (t i) x = 0)
    (hr : ∀ v : E, (∀ i, fderiv ℂ (J (t i)) x v = 0) → v = 0) :
    (n : WithBot ℕ∞) ≤ ringKrullDim R := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let d := ContinuousLinearMap.pi fun i => fderiv ℂ (J (t i)) x
  have hi : Function.Injective d.toLinearMap := by
    rw [← LinearMap.ker_eq_bot]
    exact eq_bot_iff.mpr fun v hv => hr v fun i => congrFun (LinearMap.mem_ker.mp hv) i
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := d.toLinearMap) (by simp [hn])).mp hi
  let e := (LinearEquiv.ofBijective d.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv
  let G := fun z i => J (t i) z
  have hG : ContDiffAt ℂ 1 G x := contDiffAt_pi.mpr fun i => hJ (t i)
  have he : G x = 0 := funext hz
  have hd : HasFDerivAt G (e : E →L[ℂ] (Fin n → ℂ)) x := by
    change HasFDerivAt G d x
    exact hasFDerivAt_pi.mpr fun i => ((hJ (t i)).differentiableAt (by simp)).hasFDerivAt
  have hne : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  let B := hG.localInverse hd hne
  have hB : ContDiffAt ℂ 1 B 0 := he ▸ hG.to_localInverse hd hne
  have hb : B 0 = x := he ▸ hG.localInverse_apply_image hd hne
  have ht : Tendsto B (𝓝 0) (𝓝 x) := hb ▸ hB.continuousAt.tendsto
  have hinv : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), G (B z) = z :=
    he ▸ (hG.hasStrictFDerivAt' hd hne).eventually_right_inverse
  refine regular_lower (fun a => J a ∘ B) ?_ ?_ ?_ t ?_
  · intro a
    exact (show ContDiffAt ℂ 1 (J a) (B 0) by rw [hb]; exact hJ a).comp 0 hB
  · exact (congrArg (J 1) hb).trans h₁
  · intro a b
    exact ⟨(hop a b).1.comp_tendsto ht, (hop a b).2.comp_tendsto ht⟩
  · intro i
    filter_upwards [hinv] with z h
    exact congrFun h i

private lemma regular_dimension {M : Scheme.{0}} {Y : Type*} [TopologicalSpace Y]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]
    {m : Y → M} {ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ}
    [FiniteDimensional ℂ E] {n : ℕ}
    (hn : Module.finrank ℂ E = n) (hs : nativeDiscPointSections E m ε) (p : Y)
    (hpar : nativeDiscPointParameters m ε (chartAt E p) (chartAt E p p))
    (hc : ∀ a : ℂ, ∃ c : Γ(M, ⊤), ∀ y, ε y (M.presheaf.germ ⊤ (m y) (by simp) c) = a)
    (t : Fin n → M.presheaf.stalk (m p)) (ht : RingHom.ker (ε p) = Ideal.span (Set.range t)) :
    (n : WithBot ℕ∞) ≤ ringKrullDim (M.presheaf.stalk (m p)) := by
  let c := chartAt E p
  let x := c p
  have h₀ : c.symm x = p := c.left_inv (mem_chart_source E p)
  have hlim : Tendsto c.symm (𝓝 x) (𝓝 p) := by
    have h := (c.continuousAt_symm (c.map_source (mem_chart_source E p))).tendsto
    simpa only [x, c.left_inv (mem_chart_source E p)] using h
  obtain ⟨F, hF, he, hrep⟩ := stalk_representatives hs p
  let J := fun a => F a ∘ c.symm
  have hJ (a) : ContDiffAt ℂ 1 (J a) x := by
    have h : ContDiffAt ℂ ∞ (J a) x := by
      have h := contMDiffAt_iff_source.mp (hF a)
      simpa [contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt, J, c, x] using h
    exact h.of_le (by simp)
  have hd (a) := (hJ a).differentiableAt (by simp)
  have hop (a b) : J (a + b) =ᶠ[𝓝 x] J a + J b ∧ J (a * b) =ᶠ[𝓝 x] J a * J b := by
    obtain ⟨ha, hb⟩ := stalk_operations p hs.1.1 F hrep a b
    exact ⟨ha.comp_tendsto hlim, hb.comp_tendsto hlim⟩
  have hconst (z : ℂ) : ∃ a, J a =ᶠ[𝓝 x] fun _ => z := by
    obtain ⟨s, h⟩ := hc z
    refine ⟨M.presheaf.germ ⊤ (m p) (by simp) s, ?_⟩
    filter_upwards [hlim.eventually (hrep ⊤ (by simp) s)] with y hy
    exact (hy (by simp)).trans (h _)
  have hev (a) : J a x = ε p a := by
    change F a (c.symm x) = _
    rw [h₀, he]
  refine regular_inverse hn J x hJ ((hev 1).trans (map_one _)) hop t ?_ ?_
  · intro i
    rw [hev, ← RingHom.mem_ker, ht]
    exact Ideal.subset_span (Set.mem_range_self i)
  intro v hv
  have hall := stalk_direction (ε p) J x v hd hev hop hconst t ht hv
  obtain ⟨U, hU, l, u, G, hG, hg⟩ := hpar
  have hu : m p ∈ U := h₀ ▸ (show m (c.symm x) ∈ U from hU)
  let a := fun i => M.presheaf.germ U (m p) hu (u i)
  let Q := fun z i => J (a i) z
  have hQ : HasFDerivAt Q (ContinuousLinearMap.pi fun i => fderiv ℂ (J (a i)) x) x :=
    hasFDerivAt_pi.mpr fun i => (hd (a i)).hasFDerivAt
  have hval (z) (hz : m (c.symm z) ∈ U)
      (h : ∀ i, F (a i) (c.symm z) = ε _ (M.presheaf.germ U _ hz (u i))) :
      Q z = fun i => ε _ (M.presheaf.germ U _ hz (u i)) := funext h
  have hr : ∀ᶠ z in 𝓝 x, ∀ hz : m (c.symm z) ∈ U, Q z =
      fun i => ε _ (M.presheaf.germ U _ hz (u i)) := by
    filter_upwards [hlim.eventually (eventually_all.mpr fun i => hrep U hu (u i))] with z hz hz'
    exact hval z hz' (fun i => hz i hz')
  have hG' : DifferentiableAt ℂ G (Q x) := by rw [hr.self_of_nhds hU]; exact hG
  have hi : G ∘ Q =ᶠ[𝓝 x] id := by
    filter_upwards [hg, hr,
      hlim.eventually (hs.1.1.continuousAt (U.isOpen.mem_nhds hu))] with z h₁ h₂ hz
    rw [Function.comp_apply, h₂ hz]
    exact h₁ hz
  have heq := (hG'.hasFDerivAt.comp x hQ).fderiv.symm.trans hi.fderiv_eq
  rw [fderiv_id] at heq
  have hz : (ContinuousLinearMap.pi fun i => fderiv ℂ (J (a i)) x) v = 0 :=
    funext fun i => hall (a i)
  exact (DFunLike.congr_fun heq v).symm.trans
    (by rw [ContinuousLinearMap.comp_apply, hz, _root_.map_zero])

/-- At each resolution point the analytic germs cut out a chain of primes.
The same number of generators gives the upper bound. Transfer across
the actual stalk isomorphism on the specified open. -/
theorem native_disc_marking_pointregular : nativeDiscMarkingPointregularContract := by
  intro M X _ p F _ _ _ Y _ _ _ m ε _ n hn hs hpar hc hdim
  have hr (y : Y) : ringKrullDim (M.presheaf.stalk (m y)) = n ∧
      IsRegularLocalRing (M.presheaf.stalk (m y)) := by
    obtain ⟨t, ht⟩ := hdim y
    have hlow := regular_dimension hn hs y (hpar y) hc t ((local_kernel (ε y)).trans ht)
    refine ⟨le_antisymm (parameters_dim t ht) hlow, ?_⟩
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    apply le_trans _ hlow
    have h : (IsLocalRing.maximalIdeal (M.presheaf.stalk (m y))).spanFinrank ≤ n := by
      rw [ht, Ideal.span]
      apply le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range t))
      rw [← Set.image_univ]
      simpa using Set.ncard_image_le (f := t) (Set.finite_univ (α := Fin n))
    exact_mod_cast h
  refine ⟨hr, ?_⟩
  intro x
  obtain ⟨O, hO, hI⟩ : ∃ O : X.Opens, p (m x.val) ∈ O ∧ IsIso (p ∣_ O) :=
    interior_subset (s := {y | ∃ U : X.Opens, p (m y) ∈ U ∧ IsIso (p ∣_ U)}) x.property
  have : IsIso (p.stalkMap (m x.val)) := original_iso p O ⟨m x.val, hO⟩
  let e := (asIso (p.stalkMap (m x.val))).commRingCatIsoToRingEquiv
  obtain ⟨hd, hreg⟩ := hr x.val
  exact ⟨(ringKrullDim_eq_of_ringEquiv e).trans hd, IsRegularLocalRing.of_ringEquiv e.symm⟩

end DifferentialGeometry.PDE.RicciFlow
end
