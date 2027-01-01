/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointaxes

/-! # Algebraic regular parameters and analytic conormals -/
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

/-- In a common affine frame the active equations are among the regular parameters
generating the kernel of evaluation on the original stalk. -/
def nativeDiscPointStalk {M : Scheme.{0}} (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (n : ℕ) {δ : Type*} (D₀ : δ → M.Opens) (r : Y → δ → ℝ) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y) (W : Ω → ℝ) : Prop :=
  ∀ p : Y, ∃ (V : M.Opens) (I : Finset δ) (s : δ → Γ(M, V)) (ℓ : ℕ)
      (A C : Y → ℝ) (H : δ → Y → ℝ),
    let D := ∏ i ∈ I, s i
    let L := Localization.Away D
    ∃ (hv : m p ∈ V) (t : Fin n → Γ(M, V)) (k : δ → Fin n),
    (∀ i, ∀ z ∈ V, z ∈ D₀ i ↔ z ∈ M.basicOpen (s i)) ∧
    Set.InjOn k (I : Set δ) ∧ (∀ i ∈ I, s i = t (k i)) ∧
    RingHom.ker (ε p) = Ideal.span (Set.range fun i => M.presheaf.germ V (m p) hv (t i)) ∧
    IsAffineOpen V ∧ 0 < ℓ ∧
    (∀ i ∈ I, Prime (s i)) ∧ (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ s i ∣ s j) ∧
    (∀ i ∉ I, s i = 1) ∧
    ∃ (u : L) (d : ℕ) (B : Γ(M, V)), IsUnit u ∧
      u * algebraMap Γ(M, V) L D ^ d = algebraMap Γ(M, V) L B ∧
      (∀ i ∈ I, ∃ b : ℕ, emultiplicity (s i) B = b ∧ (b : ℝ) - d = ℓ * α i) ∧
      (∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ A y ∧ 0 < A y ∧
        ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ C y ∧ 0 < C y ∧
        ∀ i, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (H i) y ∧ 0 < H i y) ∧
      ∀ᶠ y in 𝓝 p, ∀ hy : m y ∈ V,
        let ev := (ε y).comp (M.presheaf.germ V (m y) hy).hom
        (∀ i, r y i = H i y * ‖ev (s i)‖ ^ 2) ∧
        ∀ h : y ∈ Ω, ∃ φ : L →+* ℂ, (∀ a, φ (algebraMap Γ(M, V) L a) = ev a) ∧
          W ⟨y, h⟩ = A y * (‖φ u‖ ^ 2 / C y) ^ (1 / (ℓ : ℝ))

/-- One algebraic choice gives the divisor germs, analytic transversality and frame data. -/
def nativeDiscMarkingPointstalkContract : Prop :=
  ∀ {M : Scheme.{0}} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ∞ Y] (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (n : ℕ) {δ : Type*} (D₀ : δ → M.Opens) (r : Y → δ → ℝ) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y) (W : Ω → ℝ),
    Module.finrank ℂ E = n → nativeDiscPointSections E m ε →
    (∀ p, nativeDiscPointParameters m ε (chartAt E p) (chartAt E p p)) →
    (∀ a : ℂ, ∃ c : Γ(M, ⊤), ∀ y, ε y (M.presheaf.germ ⊤ (m y) (by simp) c) = a) →
    nativeDiscPointStalk E m ε n D₀ r α Ω W →
    nativeDiscPointAxes E r ∧ nativeDiscPointPrime E m ε r α Ω W ∧
    (∀ y l, ∃ (V : M.Opens) (s : Γ(M, V)) (u : Y → ℝ),
      m y ∈ V ∧ ContinuousAt u y ∧ 0 < u y ∧
      (∀ t ∈ V, t ∈ D₀ l ↔ t ∈ M.basicOpen s) ∧
      ∀ᶠ x in 𝓝 y, ∀ hx : m x ∈ V,
        r x l = u x * ‖ε x (M.presheaf.germ V (m x) hx s)‖ ^ 2)

variable {M : Scheme.{0}} {Y : Type*} [TopologicalSpace Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]
  {m : Y → M} {ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ}

private lemma stalk_representatives (hs : nativeDiscPointSections E m ε) (p : Y) :
    ∃ F : M.presheaf.stalk (m p) → Y → ℂ,
      (∀ a, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (F a) p) ∧ (∀ a, F a p = ε p a) ∧
      ∀ (V : M.Opens) (hp : m p ∈ V) (t : Γ(M, V)),
        ∀ᶠ y in 𝓝 p, ∀ hy : m y ∈ V, F (M.presheaf.germ V (m p) hp t) y =
          ε y (M.presheaf.germ V (m y) hy t) := by
  choose U hu s he using fun a : M.presheaf.stalk (m p) => M.presheaf.exists_germ_eq a
  choose f _ hf using fun a => hs.1.2 (U a) p (hu a)
  let F := fun a y => f a y (s a)
  refine ⟨F, fun a => hs.2 (U a) p (hu a) (s a) _ ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun y hy => hf a y hy (s a)
  · intro a
    exact (hf a p (hu a) (s a)).trans (congrArg (ε p) (he a))
  · intro V hp t
    let a := M.presheaf.germ V (m p) hp t
    obtain ⟨W, hw, i, j, h⟩ := M.presheaf.germ_eq (m p) (hu a) hp (s a) t (he a)
    filter_upwards [hs.1.1.continuousAt (W.isOpen.mem_nhds hw)] with y hy _
    have eq := congrArg (M.presheaf.germ W (m y) hy) h
    rw [M.presheaf.germ_res_apply, M.presheaf.germ_res_apply] at eq
    exact (hf a y (i.le hy) _).trans (congrArg (ε y) eq)

private lemma stalk_operations (p : Y) (hm : Continuous m)
    (F : M.presheaf.stalk (m p) → Y → ℂ)
    (hF : ∀ (V : M.Opens) (hp : m p ∈ V) (t : Γ(M, V)),
      ∀ᶠ y in 𝓝 p, ∀ hy : m y ∈ V, F (M.presheaf.germ V (m p) hp t) y =
        ε y (M.presheaf.germ V (m y) hy t))
    (a b : M.presheaf.stalk (m p)) :
    F (a + b) =ᶠ[𝓝 p] F a + F b ∧ F (a * b) =ᶠ[𝓝 p] F a * F b := by
  obtain ⟨U, hu, s, rfl⟩ := M.presheaf.exists_germ_eq a
  obtain ⟨V, hv, t, rfl⟩ := M.presheaf.exists_germ_eq b
  let W := U ⊓ V
  have hw : m p ∈ W := ⟨hu, hv⟩
  let i : W ⟶ U := homOfLE inf_le_left
  let j : W ⟶ V := homOfLE inf_le_right
  let u := M.presheaf.map i.op s
  let v := M.presheaf.map j.op t
  have hadd := hF W hw (u + v)
  have hmul := hF W hw (u * v)
  have hs := hF W hw u
  have ht := hF W hw v
  rw [← M.presheaf.germ_res_apply i (m p) hw s, ← M.presheaf.germ_res_apply j (m p) hw t]
  rw [map_add] at hadd
  rw [map_mul] at hmul
  constructor
  · filter_upwards [hm.continuousAt (W.isOpen.mem_nhds hw), hadd, hs, ht] with y hy he h₁ h₂
    rw [Pi.add_apply, he hy, h₁ hy, h₂ hy, map_add, map_add]
  · filter_upwards [hm.continuousAt (W.isOpen.mem_nhds hw), hmul, hs, ht] with y hy he h₁ h₂
    rw [Pi.mul_apply, he hy, h₁ hy, h₂ hy, map_mul, map_mul]

private lemma stalk_direction {R : Type*} [CommRing R] (ev : R →+* ℂ)
    (F : R → E → ℂ) (x v : E) (hs : ∀ a, DifferentiableAt ℂ (F a) x)
    (he : ∀ a, F a x = ev a)
    (hop : ∀ a b, F (a + b) =ᶠ[𝓝 x] F a + F b ∧ F (a * b) =ᶠ[𝓝 x] F a * F b)
    (hc : ∀ z : ℂ, ∃ a, F a =ᶠ[𝓝 x] fun _ => z) {n : ℕ}
    (t : Fin n → R) (ht : RingHom.ker ev = Ideal.span (Set.range t))
    (hv : ∀ i, fderiv ℂ (F (t i)) x v = 0) :
    ∀ a, fderiv ℂ (F a) x v = 0 := by
  let d := fun a => fderiv ℂ (F a) x v
  have hadd (a b) : d (a + b) = d a + d b := by
    unfold d
    rw [(hop a b).1.fderiv_eq, ((hs a).hasFDerivAt.add (hs b).hasFDerivAt).fderiv]
    rfl
  have hk (a) (ha : a ∈ RingHom.ker ev) : d a = 0 := by
    rw [ht, Ideal.span] at ha
    induction ha using Submodule.span_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact hv i
    | zero => simpa using (hadd 0 0).symm
    | add a b _ _ h₁ h₂ => rw [hadd, h₁, h₂, zero_add]
    | smul b a ha ih =>
      have hz : ev a = 0 := RingHom.mem_ker.mp (by rw [ht]; exact ha)
      change d (b * a) = 0
      unfold d at ih ⊢
      rw [(hop b a).2.fderiv_eq, ((hs b).hasFDerivAt.mul (hs a).hasFDerivAt).fderiv,
        _root_.add_apply, _root_.smul_apply, _root_.smul_apply, he a, hz, ih,
        zero_smul, smul_zero, zero_add]
  intro a
  obtain ⟨b, hb⟩ := hc (ev a)
  have hb' : ev b = ev a := (he b).symm.trans hb.eq_of_nhds
  have hd : d b = 0 := by simp [d, hb.fderiv_eq]
  have ha : a - b ∈ RingHom.ker ev := by rw [RingHom.mem_ker, map_sub, hb', sub_self]
  have := hadd (a - b) b
  rw [sub_add_cancel, hk _ ha, hd, zero_add] at this
  exact this

private lemma independent_rows [FiniteDimensional ℂ E] {n : ℕ}
    (hn : Module.finrank ℂ E = n) (d : Fin n → E →ₗ[ℂ] ℂ)
    (h : ∀ v, (∀ i, d i v = 0) → v = 0) : LinearIndependent ℂ d := by
  let A := LinearMap.pi d
  have hi : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot]
    exact eq_bot_iff.mpr fun v hv => h v fun i => congrFun (LinearMap.mem_ker.mp hv) i
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A) (by simp [hn])).mp hi
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  obtain ⟨v, hv⟩ := hs (fun j => if i = j then 1 else 0)
  have h' (j) : d j v = if i = j then 1 else 0 := congrFun hv j
  have he := DFunLike.congr_fun hc v
  simpa [LinearMap.sum_apply, h'] using he

private lemma stalk_rank [FiniteDimensional ℂ E] {n : ℕ}
    (hn : Module.finrank ℂ E = n) (hs : nativeDiscPointSections E m ε) (p : Y)
    (hpar : nativeDiscPointParameters m ε (chartAt E p) (chartAt E p p))
    (hc : ∀ a : ℂ, ∃ c : Γ(M, ⊤), ∀ y, ε y (M.presheaf.germ ⊤ (m y) (by simp) c) = a)
    (V : M.Opens) (hp : m p ∈ V) (t : Fin n → Γ(M, V))
    (ht : RingHom.ker (ε p) = Ideal.span (Set.range fun i => M.presheaf.germ V (m p) hp (t i)))
    (f : Y → Γ(M, V) →+* ℂ)
    (hf : ∀ y (hy : m y ∈ V) a, f y a = ε y (M.presheaf.germ V (m y) hy a)) :
    LinearIndependent ℂ fun i =>
      (fderiv ℂ ((fun y => f y (t i)) ∘ (chartAt E p).symm) (chartAt E p p)).toLinearMap := by
  let c := chartAt E p
  let x := c p
  have h₀ : c.symm x = p := c.left_inv (mem_chart_source E p)
  have hlim : Tendsto c.symm (𝓝 x) (𝓝 p) := by
    have h := (c.continuousAt_symm (c.map_source (mem_chart_source E p))).tendsto
    simpa only [x, c.left_inv (mem_chart_source E p)] using h
  obtain ⟨F, hF, he, hrep⟩ := stalk_representatives hs p
  let J := fun a => F a ∘ c.symm
  have hd (a) : DifferentiableAt ℂ (J a) x := by
    have h : ContDiffAt ℂ ∞ (J a) x := by
      have h := contMDiffAt_iff_source.mp (hF a)
      simpa [contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt, J, c, x] using h
    exact h.differentiableAt (by simp)
  have hop (a b) : J (a + b) =ᶠ[𝓝 x] J a + J b ∧ J (a * b) =ᶠ[𝓝 x] J a * J b := by
    obtain ⟨ha, hb⟩ := stalk_operations p hs.1.1 F hrep a b
    exact ⟨ha.comp_tendsto hlim, hb.comp_tendsto hlim⟩
  have hconst (z : ℂ) : ∃ a, J a =ᶠ[𝓝 x] fun _ => z := by
    obtain ⟨s, h⟩ := hc z
    refine ⟨M.presheaf.germ ⊤ (m p) (by simp) s, ?_⟩
    filter_upwards [hlim.eventually (hrep ⊤ (by simp) s)] with y hy
    exact (hy (by simp)).trans (h _)
  apply independent_rows hn
  intro v hv
  have hall : ∀ a, fderiv ℂ (J a) x v = 0 := by
    refine stalk_direction (ε p) J x v hd ?_ hop hconst _ ht ?_
    · intro a
      change F a (c.symm x) = _
      rw [h₀, he]
    intro i
    have h : J (M.presheaf.germ V (m p) hp (t i)) =ᶠ[𝓝 x] (fun y => f y (t i)) ∘ c.symm := by
      filter_upwards [hlim.eventually (hrep V hp (t i)),
        hlim.eventually (hs.1.1.continuousAt (V.isOpen.mem_nhds hp))] with z hz hz'
      exact (hz hz').trans (hf _ hz' _).symm
    rw [h.fderiv_eq]
    exact hv i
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

/-- The common algebraic frame supplies all three analytic and divisor inputs. -/
theorem native_disc_marking_pointstalk : nativeDiscMarkingPointstalkContract := by
  intro M E _ _ _ Y _ _ _ m ε n δ D₀ r α Ω W hn hs hpar hc h
  refine ⟨?_, ?_, ?_⟩
  · intro p
    obtain ⟨V, I, s, _, _, _, H, hp, t, k, _, hk, ht, hgen, _, _, _, _, h₁,
      _, _, _, _, _, _, hw, hframe⟩ := h p
    obtain ⟨f, _, hf⟩ := hs.1.2 V p hp
    have hd := stalk_rank hn hs p (hpar p) hc V hp t hgen f hf
    have hm : ∀ᶠ y in 𝓝 p, m y ∈ V := hs.1.1.continuousAt (V.isOpen.mem_nhds hp)
    have he : ∀ᶠ y in 𝓝 p, ∀ i, r y i = H i y * ‖f y (s i)‖ ^ 2 := by
      filter_upwards [hm, hframe] with y hy he i
      rw [hf y hy]
      exact (he hy).1 i
    refine ⟨I, fun i y => f y (s i), H, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [he.self_of_nhds i, h₁ i hi, map_one, norm_one, one_pow, mul_one]
      exact (hw.self_of_nhds.2.2.2.2 i).2
    · intro i hi
      change f p (s i) = 0
      rw [ht i hi, hf _ hp, ← RingHom.mem_ker, hgen]
      exact Ideal.subset_span ⟨k i, rfl⟩
    · filter_upwards [hm, he, hw] with y hy he hw i
      exact ⟨hs.2 V y hy (s i) _ (Eventually.of_forall fun z hz => hf z hz _),
        (hw.2.2.2.2 i).1, (hw.2.2.2.2 i).2, he i⟩
    · have hj : Function.Injective (fun i : I => k i) :=
        fun a b e => Subtype.ext (hk a.property b.property e)
      simp_rw [show ∀ i : I, s i = t (k i) from fun i => ht i i.property]
      exact hd.comp _ hj
  · intro p
    obtain ⟨V, I, s, ℓ, A, C, H, hp, _, _, _, _, _, _, rest⟩ := h p
    exact ⟨V, I, s, ℓ, A, C, H, hp, rest⟩
  · intro p i
    obtain ⟨V, _, s, _, _, _, H, hp, _, _, hD, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, hw, hframe⟩ := h p
    have hu := hw.self_of_nhds.2.2.2.2 i
    exact ⟨V, s i, H i, hp, hu.1.continuousAt, hu.2, hD i, hframe.mono fun _ hy h => (hy h).1 i⟩

end DifferentialGeometry.PDE.RicciFlow
end
