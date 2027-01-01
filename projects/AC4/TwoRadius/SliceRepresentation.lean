import TwoRadius.NormalSlice
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Normal isotropy weights from a real orthogonal circle representation.
An oriented parametrization has period 2π. -/
open Filter Topology
noncomputable section
namespace TwoRadius.Orbit

/-- A real orthogonal circle action on the normal plane has an integral
weight. Only differentiability at zero of the orbit of one unit vector
is used. The action is given in the lifted angle coordinate. -/
theorem normal_circle_character (L : ℝ → ℂ ≃ₗᵢ[ℝ] ℂ)
    (id0 : ∀ z, L 0 z=z) (law : ∀ s t z, L (s+t) z=L s (L t z))
    (period : L (2*Real.pi) 1=1) (smooth : DifferentiableAt ℝ (fun t => L t 1) 0) :
    ∃ m : ℤ, ∀ t z, L t z=Complex.exp ((t:ℂ)*((m:ℂ)*Complex.I))*z := by
  let u := fun t => L t 1
  have linear (t : ℝ) (z : ℂ) : L t z=u t*z := by
    obtain ⟨w,rot|reflection⟩ := linear_isometry_complex (L (t/2))
    all_goals
      change L t z=L t 1*z
      rw [show t=t/2+t/2 by ring,law,law]
    · simp [rot,mul_assoc]
    · simp [reflection,rotation_apply,mul_assoc]
  have add (s t : ℝ) : u (s+t)=u s*u t := (law s t 1).trans (linear s _)
  let k := deriv u 0
  have du (t : ℝ) : HasDerivAt u (u t*k) t := by
    have d0 : HasDerivAt u k (t-t) := by simpa only [sub_self] using smooth.hasDerivAt
    have h := (d0.scomp (h := fun x : ℝ => x-t) t ((hasDerivAt_id t).sub_const t)).const_mul (u t)
    have e : (fun x => u t*u (x-t))=u := funext fun x => by rw [← add]; congr 1; ring
    convert h using 1 <;> first | exact e.symm | simp
  let Q := fun t : ℝ => u t*Complex.exp (-((t:ℂ)*k))
  have dQ (t : ℝ) : HasDerivAt Q 0 t := by
    have h := (du t).mul (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const k).neg.cexp)
    convert h using 1 <;> first | rfl | (simp [Complex.ofRealCLM_apply,Pi.neg_apply]; ring)
  have value (t : ℝ) : u t=Complex.exp ((t:ℂ)*k) := by
    have h := is_const_of_deriv_eq_zero (fun t => (dQ t).differentiableAt) (fun t => (dQ t).deriv) t 0
    change u t*Complex.exp (-((t:ℂ)*k))=u 0*Complex.exp (-((0:ℂ)*k)) at h
    rw [show u 0=1 from id0 1,Complex.exp_neg] at h
    simp only [zero_mul,neg_zero,Complex.exp_zero,one_mul] at h
    field_simp [Complex.exp_ne_zero] at h
    exact h
  have per : Complex.exp (((2*Real.pi:ℝ):ℂ)*k)=1 := (value _).symm.trans period
  obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp per
  have hk : k=(m:ℂ)*Complex.I := by
    have nn : (2*(Real.pi:ℂ))≠0 := mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
    apply mul_left_cancel₀ nn
    push_cast at hm
    rw [hm]; ring
  exact ⟨m,fun t z => (linear t z).trans (by rw [value,hk])⟩

/-- A nontrivial orbit has strictly positive unsigned weight. At a real
normal displacement s the infinitesimal squared metric length equals
the signed-radius square computed from that weight. -/
theorem SphereSlice.weight_from_action (D : SphereSlice) (L : ℝ → ℂ ≃ₗᵢ[ℝ] ℂ)
    (id0 : ∀ z, L 0 z=z) (law : ∀ s t z, L (s+t) z=L s (L t z))
    (period : L (2*Real.pi) 1=1) (smooth : DifferentiableAt ℝ (fun t => L t 1) 0)
    (nontrivial : ∃ t z, L t z≠z) :
    ∃ n : ℕ, 0<n ∧ SignedBolt (D.profile n) n ∧ ∀ s : ℝ,
      let v := deriv (fun θ => L θ (s:ℂ)) 0
      D.m (s:ℂ) v v=(D.b n s)^2 := by
  obtain ⟨m,hm⟩ := normal_circle_character L id0 law period smooth
  have hn : m≠0 := by
    rintro rfl
    obtain ⟨t,z,h⟩ := nontrivial
    exact h (by simpa using hm t z)
  have pos := Int.natAbs_pos.mpr hn
  refine ⟨m.natAbs,pos,D.signed_bolt pos,fun s => ?_⟩
  have h := ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const ((m:ℂ)*Complex.I)).cexp.mul_const (s:ℂ)
  have rate : HasDerivAt (fun θ => L θ (s:ℂ)) (((m:ℝ)*s) • Complex.I) 0 := by
    rw [funext fun θ => hm θ (s:ℂ)]
    convert h using 1 <;> try rfl
    rw [Complex.real_smul,Complex.ofReal_mul]; simp [Complex.ofRealCLM_apply]; ring
  dsimp only
  rw [rate.deriv,D.orbit_length_sq]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  have eq : (m.natAbs:ℝ)=|(m:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
  rw [eq]
  rcases le_total 0 (m:ℝ) with h|h <;> simp [abs_of_nonneg,abs_of_nonpos,h]

/-- An invariant normal-plane metric for a nontrivial real orthogonal
circle action supplies the half-turn, the signed extensions, and their
positive integral collapse weight. No parity is imposed on the input. -/
theorem PlaneMetric.signed_from_isotropy (D : PlaneMetric) (L : ℝ → ℂ ≃ₗᵢ[ℝ] ℂ)
    (id0 : ∀ z, L 0 z=z) (law : ∀ s t z, L (s+t) z=L s (L t z))
    (period : L (2*Real.pi) 1=1) (smooth : DifferentiableAt ℝ (fun t => L t 1) 0)
    (nontrivial : ∃ t z, L t z≠z)
    (horizontal : ∀ t z, D.h (L t z)=D.h z) (potential : ∀ t z, D.f (L t z)=D.f z)
    (metric : ∀ t z u v, D.m (L t z) (L t u) (L t v)=D.m z u v) :
    ∃ S : SphereSlice, S.toPlaneMetric=D ∧ ∃ n : ℕ, 0<n ∧ SignedBolt (S.profile n) n ∧
      ∀ s : ℝ, let v := deriv (fun θ => L θ (s:ℂ)) 0
               D.m (s:ℂ) v v=(S.b n s)^2 := by
  obtain ⟨m,hm⟩ := normal_circle_character L id0 law period smooth
  have nz : m≠0 := by
    rintro rfl
    obtain ⟨t,z,h⟩ := nontrivial
    exact h (by simpa using hm t z)
  let t := Real.pi/(m:ℝ)
  have half (z : ℂ) : L t z= -z := by
    rw [hm]
    have e : (t:ℂ)*((m:ℂ)*Complex.I)=(Real.pi:ℂ)*Complex.I := by
      dsimp [t]; push_cast; field_simp [show (m:ℂ)≠0 by exact_mod_cast nz]
    rw [e,Complex.exp_pi_mul_I,neg_one_mul]
  let S : SphereSlice := ⟨D,fun z => half z ▸ horizontal t z,fun z u v => by
    simpa only [half] using metric t z u v,fun z => half z ▸ potential t z⟩
  exact ⟨S,rfl,S.weight_from_action L id0 law period smooth nontrivial⟩

end TwoRadius.Orbit
