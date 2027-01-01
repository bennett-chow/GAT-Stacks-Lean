/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.ModTwoDegree
import DifferentialGeometry.Topology.Manifold.SubmersionFiber
import DifferentialGeometry.Topology.Manifold.InverseFunction
import DifferentialGeometry.Topology.Manifold.OneManifold.CircleClassification
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-! # The mod-2 degree of a map from a closed manifold to a vector space

We prove `ModTwoDegreeConstantStatement` by slicing with lines. Since the target `F` is a
vector space, a value outside the compact image has empty fibre, so it suffices that every
regular fibre has even cardinality. Fix a regular value `v`. Choose `ℓ : F →L[ℝ] ℝ` and `u`
with `ℓ u = 1`, and let `π : F → ker ℓ` be the projection along `u`.

1. (`regularFibreCountLocallyConstant`, Milnor §1, inverse function theorem) Near `v` every
   value is regular with the same fibre count.
2. (Sard) A value `c` of `π ∘ φ` close to `π v` is regular; put `v' = c + ℓ(v) u`.
3. (`even_ncard_preimage_of_slice`) The fibre `C = (π ∘ φ)⁻¹(c)` is a closed one-manifold,
   and `ℓ ∘ φ` restricted to `C` has the regular value `ℓ(v')`, with fibre `φ⁻¹(v')`.
4. (`evenRegularFibreOneManifold_of_circle`, `evenRegularFibreCircle`, Milnor, Appendix) A
   regular fibre of a smooth function on a compact one-manifold without boundary is even:
   each component is a circle, and on a circle the zeros of `g - c` are sign changes.

All steps are proved; `modTwoDegreeConstant` has no open children.

Source: Milnor, *Topology from the Differentiable Viewpoint*, §§1–4 and the appendix
(classification of one-manifolds); Guillemin–Pollack, *Differential Topology*, Ch. 2 §4.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u uE uF uK uC

namespace RicciFlow.Analysis.Manifold

/-- **Local constancy of regular fibre counts** (proved:
`regularFibreCountLocallyConstant`). For a smooth map `φ : M → F` from a compact Hausdorff
manifold with `dim E = dim F`, every value near a regular value `v` is regular and has the
same number of preimages. Source: Milnor, *Topology from the
Differentiable Viewpoint*, §1, the remark after the inverse function theorem
("`#f⁻¹(y)` is locally constant as a function of the regular value `y`"). -/
def RegularFibreCountLocallyConstantStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Type uF) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M],
    Module.finrank ℝ E = Module.finrank ℝ F → ∀ φ : M → F,
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ → ∀ v : F,
    (∀ x, φ x = v → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x)) →
    ∀ᶠ y in 𝓝 v,
      (∀ x, φ x = y → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x)) ∧
      (φ ⁻¹' {y}).ncard = (φ ⁻¹' {v}).ncard

/-- **Regular fibres on closed one-manifolds are even** (proved:
`evenRegularFibreOneManifold_of_circle evenRegularFibreCircle`). A smooth function `h` on a
compact Hausdorff manifold `C` modelled on a one-dimensional space has an even number of
points over each regular value. Source: Milnor, *Topology from the Differentiable
Viewpoint*, Appendix (a compact one-manifold is a finite union of circles and arcs; here
there is no boundary, so circles), and on a circle the signs of `h'` alternate around the
regular fibre. Here `T2Space C` is essential (a circle with a doubled point fails). -/
def EvenRegularFibreOneManifoldStatement : Prop :=
  ∀ (K : Type uK) [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    (C : Type uC) [TopologicalSpace C] [ChartedSpace K C] [IsManifold 𝓘(ℝ, K) ∞ C]
    [T2Space C] [CompactSpace C], Module.finrank ℝ K = 1 → ∀ h : C → ℝ,
    ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, ℝ) ∞ h → ∀ c : ℝ,
    (∀ x, h x = c → Function.Surjective (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, ℝ) h x)) →
    Even (h ⁻¹' {c}).ncard

/-- **Regular fibres on the circle are even** (proved: `evenRegularFibreCircle`). A smooth
function `g` on the unit circle has an even number of points over each regular value.
Source: Milnor, *Topology from the Differentiable Viewpoint*, Appendix; lifting `g` to a
periodic function on `ℝ`, the derivative changes sign between consecutive points of the
regular fibre, so these points alternate between up- and down-crossings around the circle. -/
def EvenRegularFibreCircleStatement : Prop :=
  ∀ g : Circle → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ g → ∀ c : ℝ,
    (∀ z, g z = c → Function.Surjective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) g z)) →
    Even (g ⁻¹' {c}).ncard

section RealLine

/-- A continuous function without zeros on `[p, q]` has the same sign at both ends. -/
theorem pos_iff_pos_of_forall_ne_zero {f : ℝ → ℝ} (hf : Continuous f) {p q : ℝ} (hpq : p ≤ q)
    (h0 : ∀ t ∈ Icc p q, f t ≠ 0) : (0 < f p ↔ 0 < f q) := by
  constructor
  · intro hp
    by_contra hq
    push Not at hq
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hpq hf.continuousOn ⟨hq, hp.le⟩
    exact h0 t ht hft
  · intro hq
    by_contra hp
    push Not at hp
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hpq hf.continuousOn ⟨hp, hq.le⟩
    exact h0 t ht hft

/-- Near a zero with positive derivative, a function is positive on the right and negative on
the left. -/
theorem eventually_pos_and_neg_of_hasDerivAt {f : ℝ → ℝ} {d z : ℝ} (hd : HasDerivAt f d z)
    (hz : f z = 0) (hpos : 0 < d) :
    (∀ᶠ t in 𝓝[>] z, 0 < f t) ∧ ∀ᶠ t in 𝓝[<] z, f t < 0 := by
  have hs : ∀ᶠ t in 𝓝[≠] z, 0 < slope f z t :=
    (hasDerivAt_iff_tendsto_slope.mp hd).eventually (lt_mem_nhds hpos)
  constructor
  · filter_upwards [nhdsWithin_mono z (fun t (ht : z < t) => ne_of_gt ht) hs,
      self_mem_nhdsWithin] with t ht htz
    rw [slope_def_field, hz, sub_zero] at ht
    have htz' : 0 < t - z := sub_pos.mpr htz
    exact (div_pos_iff_of_pos_right htz').mp ht
  · filter_upwards [nhdsWithin_mono z (fun t (ht : t < z) => ne_of_lt ht) hs,
      self_mem_nhdsWithin] with t ht htz
    rw [slope_def_field, hz, sub_zero] at ht
    have htz' : t - z < 0 := sub_neg.mpr htz
    rcases div_pos_iff.mp ht with h | h
    · linarith [h.2]
    · exact h.1

/-- Crossing a single zero with nonzero derivative changes the sign. -/
theorem pos_iff_not_pos_of_simple_zero {f : ℝ → ℝ} (hf : Continuous f) {p z q d : ℝ}
    (hpz : p < z) (hzq : z < q) (hz : f z = 0) (hd : HasDerivAt f d z) (hd0 : d ≠ 0)
    (h0 : ∀ t ∈ Icc p q, t ≠ z → f t ≠ 0) : (0 < f p ↔ ¬ 0 < f q) := by
  -- reduce to a positive derivative
  have key : ∀ g : ℝ → ℝ, Continuous g → g z = 0 → ∀ e : ℝ, HasDerivAt g e z → 0 < e →
      (∀ t ∈ Icc p q, t ≠ z → g t ≠ 0) → g p < 0 ∧ 0 < g q := by
    intro g hg hgz e he hepos hg0
    obtain ⟨hR, hL⟩ := eventually_pos_and_neg_of_hasDerivAt he hgz hepos
    obtain ⟨t₁, ht₁, ht₁q⟩ := (hR.and (Ioo_mem_nhdsGT hzq)).exists
    obtain ⟨t₀, ht₀, ht₀p⟩ := (hL.and (Ioo_mem_nhdsLT hpz)).exists
    have hleft := pos_iff_pos_of_forall_ne_zero hg ht₀p.1.le fun t ht =>
      hg0 t ⟨ht.1, ht.2.trans (ht₀p.2.le.trans hzq.le)⟩ (ne_of_lt (ht.2.trans_lt ht₀p.2))
    have hright := pos_iff_pos_of_forall_ne_zero hg ht₁q.2.le fun t ht =>
      hg0 t ⟨(hpz.trans ht₁q.1).le.trans ht.1, ht.2⟩ (ne_of_gt (ht₁q.1.trans_le ht.1))
    refine ⟨?_, hright.mp ht₁⟩
    have hp0 : g p ≠ 0 := hg0 p ⟨le_rfl, (hpz.trans hzq).le⟩ (ne_of_lt hpz)
    rcases lt_or_gt_of_ne hp0 with h | h
    · exact h
    · exact absurd (hleft.mp h) (not_lt.mpr ht₀.le)
  rcases lt_or_gt_of_ne hd0 with hneg | hpos
  · obtain ⟨h1, h2⟩ := key (fun t => -f t) hf.neg (by simp [hz]) (-d) hd.neg (by linarith)
      (fun t ht htz => by simpa using h0 t ht htz)
    constructor
    · intro _ hq
      linarith
    · intro _
      linarith
  · obtain ⟨h1, h2⟩ := key f hf hz d hd hpos h0
    constructor
    · intro hp
      linarith
    · intro hq
      exact absurd h2 hq

/-- **Sign changes count zeros mod 2.** If `f` is continuous, nonzero at `a` and `b`, and its
zeros in `(a, b)` are finitely many and all simple, then `f a` and `f b` have the same sign
iff the number of zeros is even. -/
theorem pos_iff_pos_iff_even_ncard_zeros (n : ℕ) : ∀ (f : ℝ → ℝ) (a b : ℝ), a ≤ b →
    Continuous f → (∀ t, f t = 0 → ∃ d ≠ 0, HasDerivAt f d t) → f a ≠ 0 → f b ≠ 0 →
    {t | t ∈ Ioo a b ∧ f t = 0}.Finite → {t | t ∈ Ioo a b ∧ f t = 0}.ncard = n →
    ((0 < f a ↔ 0 < f b) ↔ Even n) := by
  induction n with
  | zero =>
    intro f a b hab hf _ ha hb hfin hn
    have hempty := (Set.ncard_eq_zero hfin).mp hn
    refine iff_of_true (pos_iff_pos_of_forall_ne_zero hf hab fun t ht hft => ?_) ⟨0, rfl⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact ha (h ▸ hft)
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · exact hb (h' ▸ hft)
    have hmem : t ∈ {t | t ∈ Ioo a b ∧ f t = 0} := ⟨⟨h, h'⟩, hft⟩
    rw [hempty] at hmem
    exact hmem
  | succ n ih =>
    intro f a b hab hf hsimple ha hb hfin hn
    classical
    let Z := {t | t ∈ Ioo a b ∧ f t = 0}
    have hne : hfin.toFinset.Nonempty := by
      rw [Finite.toFinset_nonempty]
      exact Set.nonempty_of_ncard_ne_zero (by rw [hn]; omega)
    let z := hfin.toFinset.min' hne
    have hzZ : z ∈ Z := (Finite.mem_toFinset hfin).mp (Finset.min'_mem _ hne)
    have hzmin : ∀ t ∈ Z, z ≤ t := fun t ht =>
      Finset.min'_le _ _ ((Finite.mem_toFinset hfin).mpr ht)
    let R := insert b (hfin.toFinset.filter (z < ·))
    have hRne : R.Nonempty := ⟨b, Finset.mem_insert_self _ _⟩
    let m := R.min' hRne
    have hmR : m ∈ R := Finset.min'_mem _ hRne
    have hzm : z < m := by
      rcases Finset.mem_insert.mp hmR with h | h
      · rw [h]; exact hzZ.1.2
      · exact (Finset.mem_filter.mp h).2
    have hmb : m ≤ b := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have hmle : ∀ t ∈ Z, z < t → m ≤ t := fun t ht hzt =>
      Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨(Finite.mem_toFinset hfin).mpr ht, hzt⟩))
    let a' := (z + m) / 2
    have hza' : z < a' := by simp only [a']; linarith
    have ha'm : a' < m := by simp only [a']; linarith
    have haa' : a < a' := hzZ.1.1.trans hza'
    have ha'b : a' < b := ha'm.trans_le hmb
    have ha' : f a' ≠ 0 := fun h0 =>
      absurd (hmle a' ⟨⟨haa', ha'b⟩, h0⟩ hza') (not_le.mpr ha'm)
    obtain ⟨d, hd0, hd⟩ := hsimple z hzZ.2
    have hflip : (0 < f a ↔ ¬ 0 < f a') := by
      refine pos_iff_not_pos_of_simple_zero hf hzZ.1.1 hza' hzZ.2 hd hd0 fun t ht htz h0 => ?_
      rcases eq_or_lt_of_le ht.1 with h | h
      · exact ha (h ▸ h0)
      have htZ : t ∈ Z := ⟨⟨h, ht.2.trans_lt ha'b⟩, h0⟩
      rcases lt_or_gt_of_ne htz with h1 | h1
      · exact absurd (hzmin t htZ) (not_le.mpr h1)
      · exact absurd (hmle t htZ h1) (not_le.mpr (ht.2.trans_lt ha'm))
    have hset : {t | t ∈ Ioo a' b ∧ f t = 0} = Z \ {z} := by
      ext t
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨⟨haa'.trans h1, h2⟩, h3⟩, ne_of_gt (hza'.trans h1)⟩
      · rintro ⟨htZ, htz⟩
        have hzt : z < t := lt_of_le_of_ne (hzmin t htZ) (Ne.symm htz)
        exact ⟨⟨ha'm.trans_le (hmle t htZ hzt), htZ.1.2⟩, htZ.2⟩
    have hfin' : {t | t ∈ Ioo a' b ∧ f t = 0}.Finite := by
      rw [hset]; exact hfin.sdiff
    have hn' : {t | t ∈ Ioo a' b ∧ f t = 0}.ncard = n := by
      rw [hset, Set.ncard_sdiff_singleton_of_mem hzZ]
      have hZn : Z.ncard = n + 1 := hn
      change Z.ncard - 1 = n
      omega
    have hih := ih f a' b ha'b.le hf hsimple ha' hb hfin' hn'
    rw [Nat.even_add_one]
    tauto

end RealLine

/-- **Regular fibres on the circle are even.** Lift `g` to the `2π`-periodic function
`G = g ∘ exp`; at a base point `a` off the fibre, `G - c` has the same sign at `a` and
`a + 2π`, so it has an even number of (simple) zeros in `(a, a + 2π)`. -/
theorem evenRegularFibreCircle : EvenRegularFibreCircleStatement := by
  intro g hg c hc
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  let G : ℝ → ℝ := g ∘ Circle.exp
  have hGs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ G := hg.comp contMDiff_circleExp
  have hexpd : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
    fun t => (contMDiff_circleExp (m := ∞) t).mdifferentiableAt (by simp)
  have hgd : ∀ z, MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) g z :=
    fun z => (hg z).mdifferentiableAt (by simp)
  let ι : Circle → ℂ := fun z => (z : ℂ)
  have hι : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ ι := contMDiff_coe_sphere
  -- the velocity of `exp` is nonzero
  have hvel : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ) ≠ 0 := by
    intro t h0
    have hιd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) ι (Circle.exp t) :=
      (hι _).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp_apply (I' := 𝓡 1) t hιd (hexpd t) (1 : ℝ)
    rw [h0, map_zero] at h1
    have hder : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I))
        (Complex.exp (t * Complex.I) * (1 * Complex.I)) t :=
      ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (ι ∘ Circle.exp) t (1 : ℝ) =
        Complex.exp (t * Complex.I) * (1 * Complex.I) := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun s : ℝ => Complex.exp (s * Complex.I)) t 1 = _
      rw [hder.hasFDerivAt.fderiv]
      simp
    rw [h1] at h2
    exact mul_ne_zero (Complex.exp_ne_zero _) (by simp) h2.symm
  have hGder : ∀ t, HasDerivAt G (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) G t (1 : ℝ)) t := by
    intro t
    have hGc : ContDiff ℝ ∞ G := contMDiff_iff_contDiff.mp hGs
    have h := (hGc.differentiable (by simp) t).hasDerivAt
    have heq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) G t (1 : ℝ) = deriv G t := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [heq]
    exact h
  have hGne : ∀ t, G t = c → mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) G t (1 : ℝ) ≠ 0 := by
    intro t ht h0
    have h1 := mfderiv_comp_apply (I' := 𝓡 1) t (hgd _) (hexpd t) (1 : ℝ)
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv (𝓡 1) 𝓘(ℝ, ℝ) g (Circle.exp t)
    have hs : Function.Surjective L := hc _ ht
    have hinj : Function.Injective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
        (f := (L : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ))).mpr hs
    let V : EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ)
    have hLV : L V = 0 := by
      change mfderiv (𝓡 1) 𝓘(ℝ, ℝ) g (Circle.exp t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ)) = 0
      rw [← h1]
      exact h0
    exact hvel t (hinj (hLV.trans (map_zero L).symm))
  -- a base point off the fibre
  obtain ⟨a, ha⟩ : ∃ a, G a ≠ c := by
    by_contra hcon
    push Not at hcon
    have hconst : G = fun _ => c := funext hcon
    have h2 : HasDerivAt G 0 0 := by
      rw [hconst]
      exact hasDerivAt_const 0 c
    exact hGne 0 (hcon 0) ((hGder 0).unique h2)
  let f : ℝ → ℝ := fun t => G t - c
  have hfc : Continuous f := hGs.continuous.sub continuous_const
  have hsimple : ∀ t, f t = 0 → ∃ d ≠ 0, HasDerivAt f d t := fun t ht =>
    ⟨_, hGne t (sub_eq_zero.mp ht), (hGder t).sub_const c⟩
  have hper : f (a + 2 * Real.pi) = f a := by
    simp only [f, G, Function.comp_apply, Circle.exp_add_two_pi]
  have hfa : f a ≠ 0 := sub_ne_zero.mpr ha
  let Z := {t | t ∈ Ioo a (a + 2 * Real.pi) ∧ f t = 0}
  have hinj : InjOn Circle.exp Z :=
    (Circle.exp_injOn_Ico (by linarith)).mono fun t ht => Ioo_subset_Ico_self ht.1
  have himg : Circle.exp '' Z = g ⁻¹' {c} := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact sub_eq_zero.mp ht.2
    · intro hz
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      have hexp : Circle.exp (toIcoMod Real.two_pi_pos a s) = Circle.exp s := by
        rw [← self_sub_toIcoDiv_zsmul]
        exact Circle.periodic_exp.sub_zsmul_eq _
      have hs' := toIcoMod_mem_Ico Real.two_pi_pos a s
      have hfs' : f (toIcoMod Real.two_pi_pos a s) = 0 := by
        have hz' : g (Circle.exp s) = c := hz
        simp only [f, G, Function.comp_apply, hexp, hz', sub_self]
      refine ⟨toIcoMod Real.two_pi_pos a s, ⟨⟨lt_of_le_of_ne hs'.1 fun h => hfa ?_, hs'.2⟩,
        hfs'⟩, hexp⟩
      rw [h]
      exact hfs'
  have hfin : Z.Finite := Set.Finite.of_finite_image (by
    rw [himg]
    exact hg.finite_preimage_of_isRegularValue (by simp) hc) hinj
  have key := pos_iff_pos_iff_even_ncard_zeros Z.ncard f a (a + 2 * Real.pi)
    (by linarith [Real.pi_pos]) hfc hsimple hfa (hper ▸ hfa) hfin rfl
  rw [hper] at key
  rw [← himg, hinj.ncard_image]
  exact key.mp Iff.rfl

open DifferentialGeometry.Topology.Manifold.OneManifold in
/-- Reduction of `EvenRegularFibreOneManifoldStatement` to the circle: a compact Hausdorff
one-manifold has finitely many components, each diffeomorphic to the circle
(`nonempty_circle_diffeomorph_of_finrank_eq_one`), and the fibre count is the sum over
components. -/
theorem evenRegularFibreOneManifold_of_circle (hcirc : EvenRegularFibreCircleStatement) :
    EvenRegularFibreOneManifoldStatement.{uK, uC} := by
  intro K _ _ _ C _ _ _ _ _ hK h hh c hc
  classical
  have : LocallyConnectedSpace C := ChartedSpace.locallyConnectedSpace K C
  -- each component contributes an even number of points
  have hcomp : ∀ x : C, Even (h ⁻¹' {c} ∩ connectedComponent x).ncard := by
    intro x
    let U : TopologicalSpace.Opens C := ⟨connectedComponent x, isOpen_connectedComponent⟩
    have : CompactSpace U :=
      isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
    have : ConnectedSpace U := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
    obtain ⟨Ψ⟩ := nonempty_circle_diffeomorph_of_finrank_eq_one K K U 𝓘(ℝ, K) hK
    let g : Circle → ℝ := fun z => h (Ψ z).1
    have hvald : ∀ p : U, MDifferentiableAt 𝓘(ℝ, K) 𝓘(ℝ, K) (Subtype.val : U → C) p :=
      fun p => (contMDiff_subtype_val (n := ∞) p).mdifferentiableAt (by simp)
    have hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ g :=
      hh.comp (contMDiff_subtype_val.comp Ψ.contMDiff)
    have hgreg : ∀ z, g z = c → Function.Surjective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) g z) := by
      intro z hz r
      obtain ⟨w, hw⟩ := hc _ hz r
      obtain ⟨e, he⟩ := Ψ.isInvertible_mfderiv (x := z) (by simp)
      obtain ⟨a, ha⟩ := e.surjective (show K from w)
      refine ⟨a, ?_⟩
      have hΨd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, K) Ψ z :=
        (Ψ.contMDiff z).mdifferentiableAt (by simp)
      have hhd : MDifferentiableAt 𝓘(ℝ, K) 𝓘(ℝ, ℝ) h (Ψ z).1 :=
        (hh _).mdifferentiableAt (by simp)
      have h1 := mfderiv_comp_apply (I' := 𝓘(ℝ, K)) z hhd ((hvald _).comp z hΨd) a
      have h2 := mfderiv_comp_apply (I' := 𝓘(ℝ, K)) z (hvald _) hΨd a
      change mfderiv (𝓡 1) 𝓘(ℝ, ℝ) g z a = _ at h1
      rw [h1, h2, DifferentialGeometry.mfderiv_subtype_val_apply, ← he]
      change mfderiv 𝓘(ℝ, K) 𝓘(ℝ, ℝ) h (Ψ z).1 (e a) = r
      rw [ha]
      exact hw
    have himg : (fun z => (Ψ z).1) '' (g ⁻¹' {c}) = h ⁻¹' {c} ∩ connectedComponent x := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz, (Ψ z).2⟩
      · rintro ⟨hp, hpx⟩
        refine ⟨Ψ.symm ⟨p, hpx⟩, ?_, ?_⟩
        · change h (Ψ (Ψ.symm ⟨p, hpx⟩)).1 = c
          rw [Ψ.apply_symm_apply]
          exact hp
        · change (Ψ (Ψ.symm ⟨p, hpx⟩)).1 = p
          rw [Ψ.apply_symm_apply]
    rw [← himg, Set.ncard_image_of_injective _ (f := fun z => (Ψ z).1)
      (fun a b hab => Ψ.injective (Subtype.val_injective hab))]
    exact hcirc g hg c hgreg
  -- the fibre is finite, and its count is the sum over components
  have hfin : (h ⁻¹' {c}).Finite := hh.finite_preimage_of_isRegularValue
    (by rw [hK, Module.finrank_self]) hc
  let S := hfin.toFinset
  have hsum := Finset.card_eq_sum_card_fiberwise (f := (ConnectedComponents.mk : C → _))
    (s := S) (t := S.image ConnectedComponents.mk) (fun a ha => Finset.mem_image_of_mem _ ha)
  rw [← Set.ncard_coe_finset S, hfin.coe_toFinset] at hsum
  rw [hsum]
  refine Finset.even_sum _ fun b hb => ?_
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hb
  have hset : (({a ∈ S | ConnectedComponents.mk a = ConnectedComponents.mk x} : Finset C) :
      Set C) = h ⁻¹' {c} ∩ connectedComponent x := by
    ext a
    simp [S, connectedComponent_eq_iff_mem]
  rw [← Set.ncard_coe_finset, hset]
  exact hcomp x

section Slice

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]

/-- The projection of `F` onto `ker ℓ` along `u`, where `ℓ u = 1`. -/
def kerProj (ℓ : F →L[ℝ] ℝ) (u : F) (hu : ℓ u = 1) :
    F →L[ℝ] LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.id - (ℓ : F →ₗ[ℝ] ℝ).smulRight u).codRestrict _ (fun y => by
      simp [hu]))

omit [FiniteDimensional ℝ F] in
theorem kerProj_apply [FiniteDimensional ℝ F] (ℓ : F →L[ℝ] ℝ) (u : F) (hu : ℓ u = 1)
    (y : F) : (kerProj ℓ u hu y : F) = y - ℓ y • u := rfl

/-- The slicing step: if `c` is a regular value of `π ∘ φ` and `c + t u` is a regular value
of `φ`, then the fibre of `φ` over `c + t u` has even cardinality. -/
theorem even_ncard_preimage_of_slice
    (hB : EvenRegularFibreOneManifoldStatement.{0, u})
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {φ : M → F} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ)
    (ℓ : F →L[ℝ] ℝ) (u : F) (hu : ℓ u = 1)
    (c : LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ)) (t : ℝ)
    (hc : ∀ x, kerProj ℓ u hu (φ x) = c →
      Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ))
        (fun x => kerProj ℓ u hu (φ x)) x))
    (hreg : ∀ x, φ x = (c : F) + t • u →
      Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x)) :
    Even (φ ⁻¹' {(c : F) + t • u}).ncard := by
  let π := kerProj ℓ u hu
  let f₁ : M → LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ) := fun x => π (φ x)
  have hf₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ)) ∞ f₁ :=
    π.contMDiff.comp hφ
  let _ := DifferentialGeometry.Topology.Manifold.regularFiberChartedSpace f₁ c hf₁ hc
  have _ := DifferentialGeometry.Topology.Manifold.regularFiberIsManifold f₁ c hf₁ hc
  have hval :=
    DifferentialGeometry.Topology.Manifold.contMDiff_regularFiberInclusion f₁ c hf₁ hc
  have : CompactSpace {x : M // f₁ x = c} :=
    isCompact_iff_compactSpace.mp (isClosed_eq hf₁.continuous continuous_const).isCompact
  have hsurj : Function.Surjective (ℓ : F →ₗ[ℝ] ℝ) := fun r => ⟨r • u, by simp [hu]⟩
  have hG :
      Module.finrank ℝ (LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ)) + 1 = Module.finrank ℝ F := by
    have h := LinearMap.finrank_range_add_finrank_ker (ℓ : F →ₗ[ℝ] ℝ)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at h
    omega
  have hK : Module.finrank ℝ
      (Fin (Module.finrank ℝ E - Module.finrank ℝ (LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ))) → ℝ) =
        1 := by
    rw [Module.finrank_fin_fun]
    omega
  let h : {x : M // f₁ x = c} → ℝ := fun x => ℓ (φ x.1)
  have hh := (ℓ.contMDiff (n := ∞)).comp (hφ.comp hval)
  -- a point of `F` is determined by its projection and its `ℓ`-coordinate
  have hdecomp : ∀ y : F, π y = c → ℓ y = t → y = (c : F) + t • u := by
    intro y h1 h2
    have h3 : ((π y : LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ)) : F) = y - ℓ y • u := rfl
    rw [h1, h2] at h3
    rw [h3, sub_add_cancel]
  have hπ : π ((c : F) + t • u) = c := by
    apply Subtype.ext
    rw [kerProj_apply]
    have hc0 : ℓ (c : F) = 0 := c.2
    simp [hc0, hu]
  have hℓ : ℓ ((c : F) + t • u) = t := by
    have hc0 : ℓ (c : F) = 0 := c.2
    simp [hc0, hu]
  have key := hB _ {x : M // f₁ x = c} hK h hh t ?_
  · have himg : Subtype.val '' (h ⁻¹' {t}) = φ ⁻¹' {(c : F) + t • u} := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hdecomp _ z.2 hz
      · intro hx
        have hx' : φ x = (c : F) + t • u := hx
        refine ⟨⟨x, ?_⟩, ?_, rfl⟩
        · change π (φ x) = c
          rw [hx', hπ]
        · change ℓ (φ x) = t
          rw [hx', hℓ]
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact key
  · intro z hz
    have hzv : φ z.1 = (c : F) + t • u := hdecomp _ z.2 hz
    have : Nontrivial
        (Fin (Module.finrank ℝ E - Module.finrank ℝ (LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ))) → ℝ) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hK]; norm_num)
    obtain ⟨e, he⟩ := exists_ne
      (0 : Fin (Module.finrank ℝ E - Module.finrank ℝ (LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ))) → ℝ)
    have hφd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) φ z.1 :=
      (hφ z.1).mdifferentiableAt (by simp)
    have hvd := (hval z).mdifferentiableAt (by simp)
    have hVinj := DifferentialGeometry.Topology.Manifold.mfderiv_regularFiberInclusion_injective
      f₁ c hf₁ hc z
    let D : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ z.1
    let V : (Fin (Module.finrank ℝ E -
        Module.finrank ℝ (LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ))) → ℝ) →L[ℝ] E :=
      mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ E -
        Module.finrank ℝ (LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ))) → ℝ)) 𝓘(ℝ, E)
        (Subtype.val : {x : M // f₁ x = c} → M) z
    let L : (Fin (Module.finrank ℝ E -
        Module.finrank ℝ (LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ))) → ℝ) →L[ℝ] ℝ :=
      mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ E -
        Module.finrank ℝ (LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ))) → ℝ)) 𝓘(ℝ, ℝ) h z
    have hDinj : Function.Injective D := by
      have hs : Function.Surjective D := hreg z.1 hzv
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
        (f := (D : E →ₗ[ℝ] F))).mpr hs
    -- `π (D (V e)) = 0`, since `π ∘ φ` is constant on the fibre
    have hzero : π (D (V e)) = 0 := by
      have hconst : ((π : F → LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ)) ∘ φ) ∘
          (Subtype.val : {x : M // f₁ x = c} → M) = fun _ => c :=
        funext fun w => w.2
      have h1 := mfderiv_comp_apply (I' := 𝓘(ℝ, E)) z
        ((π.mdifferentiableAt).comp z.1 hφd) hvd e
      have h2 := mfderiv_comp_apply (I' := 𝓘(ℝ, F)) z.1 π.mdifferentiableAt hφd (V e)
      rw [hconst, mfderiv_const] at h1
      rw [ContinuousLinearMap.mfderiv_eq] at h2
      change (0 : (Fin (Module.finrank ℝ E -
        Module.finrank ℝ (LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ))) → ℝ) →L[ℝ]
          LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ)) e =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ)) (π ∘ φ) z.1 (V e) at h1
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ)) (π ∘ φ) z.1 (V e) =
        π (D (V e)) at h2
      rw [← h2, ← h1, zero_apply]
    have hy0 : D (V e) ≠ 0 := by
      intro h0
      apply he
      apply hVinj
      change V e = V 0
      rw [map_zero]
      exact hDinj (h0.trans (map_zero D).symm)
    have hℓy : ℓ (D (V e)) ≠ 0 := by
      intro h0
      apply hy0
      have h3 : ((π (D (V e)) : LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ)) : F) =
          D (V e) - ℓ (D (V e)) • u := rfl
      rw [hzero, h0, zero_smul, sub_zero] at h3
      exact h3.symm
    have hderiv : L e = ℓ (D (V e)) := by
      have h1 := mfderiv_comp_apply (I' := 𝓘(ℝ, F)) z ℓ.mdifferentiableAt
        (hφd.comp z hvd) e
      have h2 := mfderiv_comp_apply (I' := 𝓘(ℝ, E)) z hφd hvd e
      rw [ContinuousLinearMap.mfderiv_eq] at h1
      change L e = ℓ (mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ E -
        Module.finrank ℝ (LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ))) → ℝ)) 𝓘(ℝ, F) (φ ∘ Subtype.val) z e) at h1
      rw [h1, h2]
      rfl
    intro r
    let r' : ℝ := r
    refine ⟨(r' / ℓ (D (V e))) • e, ?_⟩
    have hsm := L.map_smul (r' / ℓ (D (V e))) e
    rw [hderiv] at hsm
    exact hsm.trans (div_mul_cancel₀ r' hℓy)

end Slice

section LocalConstancy

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ F] in
/-- Inverse function theorem in the form used for counting: near a point where `mfderiv φ`
is surjective (equal dimensions), `φ` is injective and open, with surjective derivative. -/
theorem exists_open_injOn_of_surjective_mfderiv [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {φ : M → F} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ) {x : M}
    (hx : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x)) :
    ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ InjOn φ O ∧
      (∀ W, IsOpen W → W ⊆ O → IsOpen (φ '' W)) ∧
      ∀ p ∈ O, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ p) := by
  let D : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x
  have hDs : Function.Surjective D := hx
  have hDi : Function.Injective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (D : E →ₗ[ℝ] F))).mpr hDs
  let e : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (D : E →ₗ[ℝ] F) ⟨hDi, hDs⟩).toContinuousLinearEquiv
  have hinv : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x).IsInvertible :=
    ⟨e, ContinuousLinearMap.ext fun _ => rfl⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ :=
    DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      isOpen_univ (mem_univ x) hφ.contMDiffOn hinv
  refine ⟨Φ.source, Φ.open_source, hxΦ, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    rw [hΦ hp, hΦ hq] at hpq
    exact Φ.toPartialEquiv.injOn hp hq hpq
  · intro W hW hWO
    rw [(hΦ.mono hWO).image_eq]
    exact Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hW hWO
  · intro p hp
    have hd : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ p := ⟨Φ, hp, hΦ⟩
    obtain ⟨e', he'⟩ := hd.isInvertible_mfderiv (by simp)
    rw [← he']
    exact e'.surjective

/-- **Local constancy of regular fibre counts** (Milnor, §1). -/
theorem regularFibreCountLocallyConstant :
    RegularFibreCountLocallyConstantStatement.{u, uE, uF} := by
  intro E _ _ _ F _ _ _ M _ _ _ _ _ hdim φ hφ v hreg
  have hS := hφ.finite_preimage_of_isRegularValue hdim hreg
  have hloc : ∀ x ∈ φ ⁻¹' {v}, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ InjOn φ O ∧
      (∀ W, IsOpen W → W ⊆ O → IsOpen (φ '' W)) ∧
      ∀ p ∈ O, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ p) :=
    fun x hx => exists_open_injOn_of_surjective_mfderiv hdim hφ (hreg x hx)
  choose! O hOo hxO hOinj hOimg hOreg using hloc
  obtain ⟨U, hU, hUdisj⟩ := hS.t2_separation
  let O' : M → Set M := fun x => O x ∩ U x
  have hO'o : ∀ x ∈ φ ⁻¹' {v}, IsOpen (O' x) := fun x hx => (hOo x hx).inter (hU x).2
  have hO'img : ∀ x ∈ φ ⁻¹' {v}, IsOpen (φ '' O' x) :=
    fun x hx => hOimg x hx _ (hO'o x hx) inter_subset_left
  let Kc : Set M := (⋃ x ∈ φ ⁻¹' {v}, O' x)ᶜ
  have hKc : IsCompact Kc :=
    (isOpen_biUnion fun x hx => hO'o x hx).isClosed_compl.isCompact
  have hKcimg : IsClosed (φ '' Kc) := (hKc.image hφ.continuous).isClosed
  let N : Set F := (⋂ x ∈ φ ⁻¹' {v}, φ '' O' x) ∩ (φ '' Kc)ᶜ
  have hNo : IsOpen N := (hS.isOpen_biInter hO'img).inter hKcimg.isOpen_compl
  have hvN : v ∈ N := by
    refine ⟨mem_iInter₂.mpr fun x hx => ⟨x, ⟨hxO x hx, (hU x).1⟩, hx⟩, ?_⟩
    rintro ⟨p, hp, hpv⟩
    exact hp (mem_biUnion (x := p) hpv ⟨hxO p hpv, (hU p).1⟩)
  filter_upwards [hNo.mem_nhds hvN] with y hy
  have hcover : ∀ p, φ p = y → ∃ x ∈ φ ⁻¹' {v}, p ∈ O' x := by
    intro p hp
    by_contra hcon
    refine hy.2 ⟨p, ?_, hp⟩
    intro hmem
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp hmem
    exact hcon ⟨x, hx, hpx⟩
  have hdisj : ∀ x ∈ φ ⁻¹' {v}, ∀ x' ∈ φ ⁻¹' {v}, ∀ p, p ∈ O' x → p ∈ O' x' → x = x' :=
    fun x hx x' hx' p hp hp' =>
      hUdisj.elim hx hx' (not_disjoint_iff.mpr ⟨p, hp.2, hp'.2⟩)
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨x, hx, hpx⟩ := hcover p hp
    exact hOreg x hx p hpx.1
  · refine Set.ncard_congr (fun p hp => (hcover p hp).choose) (fun p hp =>
      (hcover p hp).choose_spec.1) ?_ ?_
    · intro p q hp hq hpq
      have h1 := (hcover p hp).choose_spec
      have h2 := (hcover q hq).choose_spec
      rw [hpq] at h1
      have hpy : φ p = y := hp
      have hqy : φ q = y := hq
      exact hOinj _ h2.1 h1.2.1 h2.2.1 (hpy.trans hqy.symm)
    · intro x hx
      obtain ⟨p, hp, hpy⟩ := mem_iInter₂.mp hy.1 x hx
      refine ⟨p, hpy, ?_⟩
      have h1 := (hcover p hpy).choose_spec
      exact hdisj _ h1.1 x hx p h1.2 hp

end LocalConstancy

section Main

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]

/-- **Regular fibres are even** (over the two children). For a smooth map from a closed
manifold to an equidimensional nonzero vector space, every regular fibre has even
cardinality. -/
theorem even_ncard_preimage_of_isRegularValue
    (hA : RegularFibreCountLocallyConstantStatement.{u, uE, uF})
    (hB : EvenRegularFibreOneManifoldStatement.{0, u}) [Nontrivial F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {φ : M → F} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ) {v : F}
    (hreg : ∀ x, φ x = v → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x)) :
    Even (φ ⁻¹' {v}).ncard := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : F)
  have hn : ‖u₀‖ ≠ 0 := norm_ne_zero_iff.mpr hu₀
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ u₀ hn
  let u : F := ‖u₀‖⁻¹ • u₀
  have hu : ℓ u = 1 := by
    change ℓ (‖u₀‖⁻¹ • u₀) = 1
    rw [map_smul, hℓ, smul_eq_mul, RCLike.ofReal_real_eq_id, id, inv_mul_cancel₀ hn]
  let π := kerProj ℓ u hu
  let f₁ : M → LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ) := fun x => π (φ x)
  have hf₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ)) ∞ f₁ :=
    π.contMDiff.comp hφ
  obtain ⟨V, hV, hVo, hvV⟩ := eventually_nhds_iff.mp (hA E F M hdim φ hφ v hreg)
  let U : Set (LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ)) := {c | (c : F) + ℓ v • u ∈ V}
  have hUo : IsOpen U := hVo.preimage (by fun_prop)
  have hU : π v ∈ U := by
    change ((π v : LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ)) : F) + ℓ v • u ∈ V
    rw [kerProj_apply, sub_add_cancel]
    exact hvV
  let _ : MeasurableSpace (LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ)) := borel _
  have _ : BorelSpace (LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ)) := ⟨rfl⟩
  have hnull := hf₁.sard_of_isCompact isCompact_univ Measure.addHaar
  have hpos := hUo.measure_pos Measure.addHaar ⟨_, hU⟩
  obtain ⟨c, hcU, hcreg⟩ : ∃ c ∈ U, c ∉ f₁ '' {x | x ∈ univ ∧
      ¬ Function.Surjective
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ)) f₁ x)} := by
    by_contra hcon
    push Not at hcon
    exact hpos.ne' (measure_mono_null hcon hnull)
  have hc : ∀ x, f₁ x = c →
      Function.Surjective
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, LinearMap.ker (ℓ : F →ₗ[ℝ] ℝ)) f₁ x) :=
    fun x hx => by_contra fun hn => hcreg ⟨x, ⟨trivial, hn⟩, hx⟩
  obtain ⟨hreg', hcount⟩ := hV _ hcU
  rw [← hcount]
  exact even_ncard_preimage_of_slice hB hdim hφ ℓ u hu c (ℓ v) hc hreg'

end Main

/-- **The mod-2 degree is well defined** (over the two children
`RegularFibreCountLocallyConstantStatement` and `EvenRegularFibreOneManifoldStatement`).
If `F = 0` then `v = w`; otherwise both regular fibres are even. -/
theorem modTwoDegreeConstant_of_children
    (hA : RegularFibreCountLocallyConstantStatement.{u, uE, uF})
    (hB : EvenRegularFibreOneManifoldStatement.{0, u}) :
    ModTwoDegreeConstantStatement.{u, uE, uF} := by
  intro E _ _ _ F _ _ _ M _ _ _ _ _ hdim φ hφ v w hv hw
  rcases subsingleton_or_nontrivial F with hF | hF
  · rw [Subsingleton.elim v w]
  · exact iff_of_true (even_ncard_preimage_of_isRegularValue hA hB hdim hφ hv)
      (even_ncard_preimage_of_isRegularValue hA hB hdim hφ hw)

/-- **The mod-2 degree is well defined.** For a smooth map `φ : M → F` from a compact
Hausdorff manifold to a vector space of the same dimension, any two regular values have
fibres of the same parity (Milnor, *Topology from the Differentiable Viewpoint*, §4). -/
theorem modTwoDegreeConstant : ModTwoDegreeConstantStatement.{u, uE, uF} :=
  modTwoDegreeConstant_of_children regularFibreCountLocallyConstant
    (evenRegularFibreOneManifold_of_circle evenRegularFibreCircle)

end RicciFlow.Analysis.Manifold
