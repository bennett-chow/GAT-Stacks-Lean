import Continuation.KirbySiebenmannAlexanderPLCone.Cuts

/-! PL coning over the full original fiber, including all points at the parameter apex. -/
noncomputable section
open Set TauCeti
namespace Smoothability.AlexanderScale
variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Finite ι]

/-- Jointly cone the base parameter and fiber for a family which is the identity
outside a bounded polyhedral patch. At height zero the entire fiber has the identity
map. Opposite signed coordinate projections give the usual closed-box hypotheses. -/
theorem piecewiseAffine_coneFiberEvaluation (s : Set A) (f : A × E → E)
    (L : ι → E →L[ℝ] ℝ) (R : ℝ) (hsep : ∀ v, (∀ i, L i v ≤ 0) → v = 0)
    (hbase : IsPiecewiseAffineOn f (s ×ˢ {v | ∀ i, L i v ≤ R}))
    (hfix : ∀ p ∈ s, ∀ v, (∃ i, R ≤ L i v) → f (p, v) = v) :
    IsPiecewiseAffineOn (coneFiberEvaluation f) (coneFiberDomain (E := E) s) := by
  classical
  let Z := (A × E) × ℝ
  let D := coneFiberDomain (E := E) s
  let S := s ×ˢ {v | ∀ i, L i v ≤ R}
  let B (i : ι) := coneCut (A := A) (L i) R
  let C : Option ι → Set Z
    | none => {z | ∀ i, B i z ≤ 0}
    | some i => {z | 0 ≤ B i z}
  have hc (i : Option ι) : IsConvexPolyhedron (C i) := by
    cases i with
    | none => exact isConvexPolyhedron_setOf_forall fun j => (B j).toContinuousAffineMap
    | some i =>
      have h := isConvexPolyhedron_setOf_le (-(B i).toContinuousAffineMap)
      change IsConvexPolyhedron {z | 0 ≤ (B i).toContinuousAffineMap z}
      simpa only [ContinuousAffineMap.neg_apply, neg_nonpos] using h
  apply affine_on_polyhedral_cuts C hc
  · intro z _
    by_cases h : ∀ i, B i z ≤ 0
    · exact mem_iUnion.mpr ⟨none, h⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact mem_iUnion.mpr ⟨some i, hi.le⟩
  intro i
  cases i with
  | none =>
    have hh : D ∩ C none ⊆ S.cone := by
      rintro ⟨⟨a, v⟩, t⟩ ⟨ha, hv⟩
      rcases Set.mem_cone.mp ha with h | ⟨ht, hs⟩
      · obtain rfl : a = 0 := congrArg Prod.fst h
        obtain rfl : t = 0 := congrArg Prod.snd h
        have he := hsep v fun i => by simpa only [B, coneCut_apply, mul_zero, sub_zero] using hv i
        subst v
        exact Set.zero_mem_cone _
      · apply Set.mem_cone.mpr
        refine Or.inr ⟨ht, hs, fun i => ?_⟩
        have he : L i v ≤ R * t := sub_nonpos.mp (hv i)
        change L i (t⁻¹ • v) ≤ R
        rw [map_smul, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ ht]
        exact he
    have hp : IsPiecewiseAffineOn (fun z : Z => (coneMap f z).1) S.cone :=
      (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap univ).comp hbase.coneMap
          (fun _ _ => trivial)
    apply (hp.mono hh).congr
    intro z hz
    by_cases h : z.2 = 0
    · have hzero : z = 0 := (Set.mem_cone.mp (hh hz)).resolve_right (by simp [h])
      subst z
      simp [coneFiberEvaluation]
    · simp [coneFiberEvaluation, h]
  | some i =>
    apply (isPiecewiseAffineOn_continuousAffineMap (coneFiberProjection (A := A) (E := E)) _).congr
    rintro ⟨⟨a, v⟩, t⟩ ⟨ha, hv⟩
    rcases Set.mem_cone.mp ha with h | ⟨ht, hs⟩
    · have ht : t = 0 := congrArg Prod.snd h
      simp [coneFiberEvaluation, ht, coneFiberProjection]
    · have he : R * t ≤ L i v := sub_nonneg.mp hv
      have hbound : R ≤ L i (t⁻¹ • v) := by
        rw [map_smul, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ ht]
        exact he
      have hvalue := hfix _ hs _ ⟨i, hbound⟩
      change (if t = 0 then v else t • f (t⁻¹ • a, t⁻¹ • v)) = v
      rw [ite_eq_right ht.ne', hvalue, smul_inv_smul₀ ht.ne']

end Smoothability.AlexanderScale
