/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import ApproximateScalar
import FilteredDivision
import PowerSeparation

/-! # A separation is incompatible with the finite scalar test

A separation in degree e would split forms to arbitrary order. Divide the
resulting numerators at one fixed degree d and test them at two points.
The two associated graded estimates and the choice of h are kept explicit.
-/

namespace MMPCheck

variable {R : Type*} [CommRing R] {I A : Ideal R} {h : R} {d : ℕ}

private theorem in_product {n m : ℕ} {x y : R} (hx : x ∈ A ^ n) (hy : y ∈ A ^ m) :
    x * y ∈ A ^ (n + m) := by
  rw [pow_add]
  exact Ideal.mul_mem_mul hx hy

private theorem in_power_product {n m k : ℕ} {x y : R}
    (hx : x ∈ I ^ k * A ^ n) (hy : y ∈ A ^ m) :
    x * y ∈ I ^ k * A ^ (n + m) := by
  rw [pow_add, ← mul_assoc]
  exact Ideal.mul_mem_mul hx hy

/-- Multiplying a degree-d form by the part of h^N on just one side of
the proposed split still gives a global multiple of h^N modulo I^k. -/
theorem split_numerator (hh : h ∈ A) (inj : LayerInjective I A h d)
    (sat : LayerSaturated I A h d) {k N : ℕ} {J L : Ideal R}
    (e : J ⊔ L = A ^ N) (ht : J * L ≤ I ^ k * A ^ (N + N))
    {a b : R} (ha : a ∈ J) (hb : b ∈ L) (hab : a + b = h ^ N)
    {x : R} (hx : x ∈ A ^ d) :
    ∃ y ∈ A ^ d, a * x - h ^ N * y ∈ I ^ k * A ^ (N + d) := by
  have hj : J ≤ A ^ N := le_sup_left.trans_eq e
  refine thick_divide_pow hh inj sat k N le_rfl (in_product (hj ha) hx) N ?_
  intro z hz
  rw [← e] at hz
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
  refine ⟨_, in_product (hj hu) hx, ?_⟩
  have hmix := (I ^ k * A ^ (N + N)).sub_mem
    (ht (Ideal.mul_mem_mul ha hv)) (ht (Ideal.mul_mem_mul hu hb))
  rw [← hab, show (u + v) * (a * x) - (a + b) * (u * x) = (a * v - u * b) * x by ring,
    ← Nat.add_assoc]
  exact in_power_product hmix hx

/-- Cancel the common denominator before applying Artin–Rees. -/
theorem split_equations (hh : h ∈ A) (inj : LayerInjective I A h d)
    {k N : ℕ} {a z b x y : R} (hz : z ∈ A ^ d) (hb : b ∈ A ^ d)
    (hx : x ∈ A ^ d) (hy : y ∈ A ^ d)
    (ez : a * b - h ^ N * z ∈ I ^ k * A ^ (N + d))
    (ey : a * x - h ^ N * y ∈ I ^ k * A ^ (N + d)) :
    z * x - b * y ∈ I ^ k := by
  apply (Ideal.mul_le_left : I ^ k * A ^ (d + d) ≤ I ^ k)
  apply thick_cancel_pow hh inj k N (by omega : d ≤ d + d)
    ((A ^ (d + d)).sub_mem (in_product hz hx) (in_product hb hy))
  rw [show h ^ N * (z * x - b * y) =
    (a * x - h ^ N * y) * b - (a * b - h ^ N * z) * x by ring, ← Nat.add_assoc]
  exact (I ^ k * A ^ (N + d + d)).sub_mem (in_power_product ey hb) (in_power_product ez hx)

private theorem test_point (p : FiberPrime I A) (hh : h ∈ A) (hp : h ∉ p.vanish 1)
    {k N : ℕ} (hk : 0 < k) {a z c : R} (ha : a ∈ A ^ N) (hz : z ∈ A ^ d)
    (eq : a * h ^ d - h ^ N * z ∈ I ^ k * A ^ (N + d))
    (hc : z - h ^ d * c ∈ I * A ^ d) :
    a ∈ p.vanish N ↔ c ∈ I := by
  have hle : I ^ k ≤ I := (Ideal.pow_le_pow_right hk).trans_eq (pow_one I)
  have eq' := fiber_ideal_le p (N + d) (Ideal.mul_mono_left hle eq)
  have hc' := fiber_ideal_le p d hc
  have same {U : Ideal R} {u v : R} (huv : u - v ∈ U) : u ∈ U ↔ v ∈ U :=
    ⟨fun hu => by simpa using U.sub_mem hu huv, fun hv => by simpa using U.add_mem huv hv⟩
  have t := same eq'
  rw [p.prime ha (Ideal.pow_mem_pow hh d), p.prime (Ideal.pow_mem_pow hh N) hz,
    or_iff_left (fiber_power p hh hp d), or_iff_right (fiber_power p hh hp N)] at t
  rw [t, same hc']
  have hc0 : c ∈ A ^ 0 := by simp
  simpa [p.base, fiber_power p hh hp d] using p.prime (Ideal.pow_mem_pow hh d) hc0

/-- On a normal base a split cannot separate two points at which the
same linear form meets the two indicated graded estimates. -/
theorem no_split [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R]
    (p q : FiberPrime I A) (hh : h ∈ A) (hp : h ∉ p.vanish 1) (hq : h ∉ q.vanish 1)
    (inj : LayerInjective I A h d) (sat : LayerSaturated I A h d) :
    ¬ SplitForms p q 1 := by
  intro split
  have hb := Ideal.pow_mem_pow hh d
  have hn : h ^ d ≠ 0 := fun e => fiber_power p hh hp d (e.symm ▸ (p.vanish d).zero_mem)
  obtain ⟨k, hk, test⟩ := scalar_test I (A ^ d) hn hb
  obtain ⟨N, J, L, e, hj, hl, ht⟩ := split_forms_order p q split k hk
  have hN := Ideal.pow_mem_pow hh N
  rw [← e] at hN
  obtain ⟨a, ha, b, hb', hab⟩ := Submodule.mem_sup.mp hN
  have cut := fun x hx => split_numerator hh inj sat e ht ha hb' hab (x := x) hx
  obtain ⟨z, hz, ez⟩ := cut _ hb
  obtain ⟨c, hc⟩ := test z hz fun x hx => by
    obtain ⟨y, hy, ey⟩ := cut _ hx
    exact ⟨y, hy, split_equations hh inj hz hb hx hy ez ey⟩
  have ha' : a ∈ A ^ N := (le_sup_left.trans_eq e : J ≤ A ^ N) ha
  have hcI := (test_point p hh hp hk ha' hz ez hc).mp (hj ha)
  have hq' := (test_point q hh hq hk ha' hz ez hc).mpr hcI
  exact fiber_power q hh hq N (hab ▸ (q.vanish N).add_mem hq' (hl hb'))

end MMPCheck
