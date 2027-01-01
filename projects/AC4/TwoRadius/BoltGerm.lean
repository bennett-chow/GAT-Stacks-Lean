import TwoRadius.SliceRepresentation
import TwoRadius.TriaxialRay

open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace TwoRadius.Orbit

/-- Extend a positive-distance coefficient across the origin with the indicated sign. -/
def signedExtension (ε : ℝ) (u : ℝ → ℝ) (t : ℝ) := if 0 ≤ t then u t else ε*u (-t)

theorem signedExtension_nonneg {ε : ℝ} {u : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    signedExtension ε u t = u t := ite_eq_left ht

theorem signedExtension_germ {ε : ℝ} {u : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    signedExtension ε u =ᶠ[𝓝 t] u := (lt_mem_nhds ht).mono fun _ h => signedExtension_nonneg h.le

/-- A scalar coefficient specified on the positive side need agree with the
signed slice model only on a neighborhood of the origin. -/
private theorem signed_extension_regular {ε δ : ℝ} {u v : ℝ → ℝ}
    (sq : ε*ε=1) (pos : 0<δ) (su : ContDiff ℝ ∞ u) (sv : ContDiff ℝ ∞ v)
    (par : ∀ t, v (-t)=ε*v t) (germ : EqOn u v (Ico 0 δ)) :
    ContDiff ℝ ∞ (signedExtension ε u) ∧ (∀ t, signedExtension ε u (-t)=ε*signedExtension ε u t) ∧
    signedExtension ε u =ᶠ[𝓝 0] v := by
  have origin : signedExtension ε u =ᶠ[𝓝 0] v := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr pos) pos] with t ht
    by_cases hp : 0 ≤ t
    · exact (signedExtension_nonneg hp).trans (germ ⟨hp,ht.2⟩)
    · have p : 0 ≤ -t := by linarith
      have l : -t < δ := by linarith [ht.1]
      rw [signedExtension,ite_eq_right hp,germ ⟨p,l⟩,par,← mul_assoc,sq,one_mul]
  refine ⟨contDiff_iff_contDiffAt.mpr (fun t => ?_),fun t => ?_,origin⟩
  · rcases lt_trichotomy t 0 with h|rfl|h
    · apply (contDiff_const.mul (su.comp contDiff_neg)).contDiffAt.congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h] with z hz
      exact ite_eq_right hz.not_ge
    · exact sv.contDiffAt.congr_of_eventuallyEq origin
    · exact su.contDiffAt.congr_of_eventuallyEq (signedExtension_germ h)
  · rcases lt_trichotomy t 0 with h|rfl|h
    · rw [signedExtension_nonneg (neg_nonneg.mpr h.le),signedExtension,ite_eq_right h.not_ge,
        ← mul_assoc,sq,one_mul]
    · simpa only [neg_zero,origin.eq_of_nhds] using par 0
    · rw [signedExtension_nonneg h.le,signedExtension,ite_eq_right (neg_lt_zero.mpr h).not_ge,neg_neg]

/-- A normal slice at the short-axis bolt. Agreement with the orbit chart
is restricted to the positive half of one disk neighborhood. -/
structure BoltGerm (a c f : ℝ → ℝ) (n : ℕ) : Prop where
  match_slice : ∃ (D : SphereSlice) (δ : ℝ), 0<δ ∧ 0<n ∧
    EqOn a D.a (Ico 0 δ) ∧ EqOn c (D.b n) (Ico 0 δ) ∧ EqOn f D.potential (Ico 0 δ)

/-- A differentiable orthogonal circle action determines the integer weight.
The orbit coefficients need match its metric and potential only on a disk germ. -/
theorem PlaneMetric.boltGerm_of_action (D : PlaneMetric) (L : ℝ → ℂ ≃ₗᵢ[ℝ] ℂ)
    (id0 : ∀ z, L 0 z=z) (law : ∀ s t z, L (s+t) z=L s (L t z))
    (period : L (2*Real.pi) 1=1) (smooth : DifferentiableAt ℝ (fun t => L t 1) 0)
    (nontrivial : ∃ t z, L t z≠z) (horizontal : ∀ t z, D.h (L t z)=D.h z)
    (potential : ∀ t z, D.f (L t z)=D.f z)
    (metric : ∀ t z u v, D.m (L t z) (L t u) (L t v)=D.m z u v)
    {a c f : ℝ → ℝ} {δ : ℝ} (pos : 0<δ)
    (h : ∀ t ∈ Ico 0 δ, 0≤a t ∧ 0≤c t ∧ a t^2=D.h (t:ℂ) ∧
      (let v := deriv (fun θ => L θ (t:ℂ)) 0; c t^2=D.m (t:ℂ) v v) ∧ f t=D.f (t:ℂ)) :
    ∃ n, BoltGerm a c f n := by
  obtain ⟨S,rfl,n,hn,_,gen⟩ := D.signed_from_isotropy L id0 law period smooth nontrivial horizontal potential metric
  refine ⟨n,⟨S,δ,pos,hn,?_,?_,fun t ht => (h t ht).2.2.2.2⟩⟩
  · intro t ht
    change a t=Real.sqrt (S.h (t:ℂ))
    rw [← (h t ht).2.2.1,Real.sqrt_sq (h t ht).1]
  · intro t ht
    have sq := ((h t ht).2.2.2.1).trans (gen t)
    have bpos : 0≤S.b n t := by
      dsimp [SphereSlice.b]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ht.1) (Real.sqrt_nonneg _)
    nlinarith only [sq,(h t ht).2.1,bpos]

theorem BoltGerm.endpoint {a c f : ℝ → ℝ} {n : ℕ} (g : BoltGerm a c f n) :
    0<a 0 ∧ c 0=0 := by
  obtain ⟨D,δ,hδ,_,ha,hc,_⟩ := g.match_slice
  have hz : (0:ℝ) ∈ Ico 0 δ := ⟨le_rfl,hδ⟩
  rw [ha hz,hc hz]
  exact ⟨Real.sqrt_pos.mpr (D.h_pos _),by simp [SphereSlice.b]⟩

/-- The canonical signed extensions preserve the observed positive orbit profiles. -/
def boltProfile (a c f : ℝ → ℝ) :=
  ofLengths (signedExtension 1 a) (signedExtension (-1) c) (signedExtension 1 f)

theorem BoltGerm.signed_bolt {a c f : ℝ → ℝ} {n : ℕ} (g : BoltGerm a c f n)
    (sa : ContDiff ℝ ∞ a) (sc : ContDiff ℝ ∞ c) (sf : ContDiff ℝ ∞ f) :
    SignedBolt (boltProfile a c f) n := by
  obtain ⟨D,δ,pos,hn,ga,gc,gf⟩ := g.match_slice
  have H := D.signed_bolt hn
  obtain ⟨aS,aP,aG⟩ := signed_extension_regular (ε := 1) (by norm_num) pos sa D.a_smooth
    (fun t => by rw [one_mul]; exact H.a_even t) ga
  obtain ⟨cS,cP,cG⟩ := signed_extension_regular (ε := -1) (by norm_num) pos sc (D.b_smooth n)
    (fun t => by rw [neg_one_mul]; exact H.b_odd t) gc
  have pf (t : ℝ) : D.potential (-t)=1*D.potential t := by simp [SphereSlice.potential,D.f_reflect]
  obtain ⟨fS,fP,_⟩ := signed_extension_regular (ε := 1) (by norm_num) pos sf D.potential_smooth pf gf
  refine ⟨aS,cS,fS.sub contDiff_const,fun t => by simpa [boltProfile,ofLengths] using aP t,
    fun t => by simpa [boltProfile,ofLengths] using cP t,
    fun t => ?_,(show 0<signedExtension 1 a 0 from aG.eq_of_nhds.symm ▸ (show 0<D.a 0 from H.horizontal_positive)),hn,cG.deriv_eq.trans H.collapse_rate,?_,?_⟩
  · change signedExtension 1 f (-t)-2=signedExtension 1 f t-2
    rw [fP,one_mul]
  · funext t
    exact ((fS.differentiable (by simp) t).hasDerivAt.sub_const 2).deriv.symm
  · refine ⟨Real.exp (-2),Real.exp_pos _,fun t => ?_⟩
    let F := signedExtension 1 f t
    change _*Real.exp (-F)=Real.exp (-2)*_*_*Real.exp (-(F-2))
    rw [show -(F-2) = -F+2 by ring,Real.exp_add,Real.exp_neg 2]
    field_simp [(Real.exp_pos 2).ne']; rfl

/-- Local slice data at the bolt and one-sided regular orbit equations give
the three inputs to the two-radius classification. -/
theorem BoltGerm.orbit_data {a c f : ℝ → ℝ} {A C : ℝ} {n : ℕ} (g : BoltGerm a c f n)
    (sa : ContDiff ℝ ∞ a) (sc : ContDiff ℝ ∞ c) (sf : ContDiff ℝ ∞ f)
    (pa : ∀ t, 0<t → 0<a t) (pc : ∀ t, 0<t → 0<c t)
    (sol : ∀ t, 0<t → SolitonOnRay a a c f t)
    (ea : AxisEnd a A) (ec : AxisEnd c C) (short : C<A)
    (pot : Tendsto (fun t => (f t-2)/t^2) atTop (𝓝 (1/4)) ∧
      Tendsto (fun t => deriv f t/t) atTop (𝓝 (1/2))) :
    Equations (boltProfile a c f) ∧ SignedBolt (boltProfile a c f) n ∧
      ConicalEnd (boltProfile a c f) A C := by
  have bolt := g.signed_bolt sa sc sf
  have fS : ContDiff ℝ ∞ (signedExtension 1 f) := by
    convert bolt.e_smooth.add (contDiff_const (c := (2:ℝ))) using 1
    funext t; change _ = signedExtension 1 f t-2+2; ring
  refine ⟨equations_of_biaxial_frame bolt.a_smooth bolt.b_smooth fS
    (fun t ht => signedExtension_nonneg ht.le ▸ pa t ht)
    (fun t ht => signedExtension_nonneg ht.le ▸ pc t ht)
    (fun t ht => (sol t ht).congr_germs (signedExtension_germ ht).symm
      (signedExtension_germ ht).symm (signedExtension_germ ht).symm (signedExtension_germ ht).symm),
    bolt,ec.pos,short,?_,?_,?_,?_,?_,?_⟩
  · exact ea.length.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ ht =>
      congrArg (· / _) (signedExtension_nonneg ht.le).symm)
  · exact ec.length.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ ht =>
      congrArg (· / _) (signedExtension_nonneg ht.le).symm)
  · exact ea.rate.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => (signedExtension_germ ht).deriv_eq.symm)
  · exact ec.rate.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => (signedExtension_germ ht).deriv_eq.symm)
  · exact pot.1.congr' ((eventually_gt_atTop (0:ℝ)).mono fun t ht =>
      congrArg (fun x => (x-2)/t^2) (signedExtension_nonneg ht.le).symm)
  · exact pot.2.congr' ((eventually_gt_atTop (0:ℝ)).mono fun t ht =>
      congrArg (· / t) (signedExtension_germ ht).deriv_eq.symm)

end TwoRadius.Orbit
