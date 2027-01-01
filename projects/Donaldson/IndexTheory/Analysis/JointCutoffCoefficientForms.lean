import DifferentialGeometry.Bundle.Section
import DifferentialGeometry.Tensor.Exterior.Defs

/-! # Global cut-off forms of a jointly smooth coefficient family

Let `C p a j` be a family of two-form coefficients which is jointly smooth in
`((p, a), q)` on the open set `{(p, q) ∈ D}`, and let `χ` be a smooth compactly
supported cutoff in the variable `q` such that `Kc ×ˢ tsupport χ ⊆ D` for a
compact set `Kc` of base points.

* `exists_jointCutoffCoefficientForms`: there is an open `V ⊇ Kc` with
  `V ×ˢ tsupport χ ⊆ D` such that every `χ ^ (m + 1) • C p a j` is jointly smooth
  on `(V ×ˢ univ) ×ˢ univ`, and such that `χ • C p a j`, `χ ^ 2 • C p a j` are the
  values of global smooth two-forms `α p a j`, `β p a j` for `p ∈ V`.

This is an abstract smoothness statement: no heat-kernel input is used. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory.Analysis

/-- The closed support of a positive power of a function lies in the closed
support of the function. -/
private theorem tsupport_pow_subset {X : Type*} [TopologicalSpace X] (χ : X → ℝ) {n : ℕ}
    (hn : n ≠ 0) : tsupport (fun q => χ q ^ n) ⊆ tsupport χ := by
  apply closure_mono
  intro y hy h0
  apply hy
  change χ y ^ n = 0
  rw [h0, zero_pow hn]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A coefficient family which is jointly smooth over an open set `D` of pairs
stays jointly smooth, over all base points `p ∈ V`, after multiplication by a
smooth function of `q` whose closed support is carried into `D` by `V`. -/
private theorem contMDiffOn_cutoff_smul_joint {D : Set (M × M)} (hD : IsOpen D)
    (c : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    (hc : ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨z.2, c z.1.1 z.1.2 z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) {V : Set M}
    (hVD : ∀ p ∈ V, ∀ q ∈ tsupport ψ, (p, q) ∈ D) :
    ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨z.2, ψ z.2 • c z.1.1 z.1.2 z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
      ((V ×ˢ (univ : Set (E [⋀^Fin 2]→L[ℝ] ℝ))) ×ˢ (univ : Set M)) := by
  intro z hz
  have hπ : ContMDiff ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I) (I.prod I) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) :=
    contMDiff_fst.fst.prodMk contMDiff_snd
  have hU : IsOpen {z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M | (z.1.1, z.2) ∈ D} :=
    hD.preimage hπ.continuous
  have hψlift : ContMDiff ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => ψ z.2) := hψ.comp contMDiff_snd
  apply ContMDiffAt.contMDiffWithinAt
  by_cases hq : z.2 ∈ tsupport ψ
  · exact hψlift.contMDiffAt.smul_bundle
      (hc.contMDiffAt (hU.mem_nhds (hVD z.1.1 hz.1.1 z.2 hq)))
  · have hzero : ∀ᶠ w in 𝓝 z, ψ w.2 = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hq).comp_tendsto continuous_snd.continuousAt
    have h0 : ContMDiffAt ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
        (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun w : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
          (⟨w.2, 0⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))) z :=
      (contMDiff_zeroSection ℝ
        (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)).contMDiffAt.comp z contMDiffAt_snd
    apply h0.congr_of_eventuallyEq
    filter_upwards [hzero] with w hw
    simp only [hw, zero_smul]

/-- A family which is jointly smooth over `(V ×ˢ univ) ×ˢ univ` has globally
smooth slices at every base point of `V`. -/
private theorem contMDiff_slice_of_joint
    (S : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    {V : Set M}
    (hS : ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨z.2, S z.1.1 z.1.2 z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
      ((V ×ˢ (univ : Set (E [⋀^Fin 2]→L[ℝ] ℝ))) ×ˢ (univ : Set M)))
    {p : M} (hp : p ∈ V) (a : E [⋀^Fin 2]→L[ℝ] ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun q : M => (⟨q, S p a q⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))) := by
  have hι : ContMDiff I ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I) ∞
      (fun q : M => ((p, a), q)) := contMDiff_const.prodMk contMDiff_id
  exact contMDiffOn_univ.mp
    (hS.comp hι.contMDiffOn (fun q _ => ⟨⟨hp, mem_univ a⟩, mem_univ q⟩))

/-- A family of sections whose slices at the base points of `V` are globally
smooth is the family of values of global smooth two-forms over `V`. -/
private theorem exists_forms_of_contMDiff_slices {V : Set M}
    (S : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    (hS : ∀ p ∈ V, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (j : ℕ),
      ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun q : M => (⟨q, S p a j q⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))) :
    ∃ α : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → DifferentialForm I M 2,
      ∀ p ∈ V, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (j : ℕ) (q : M), α p a j q = S p a j q := by
  classical
  refine ⟨fun p a j => if hp : p ∈ V then ⟨fun q => S p a j q, hS p hp a j⟩ else 0,
    fun p hp a j q => ?_⟩
  have h : (if hp : p ∈ V then
      (⟨fun q => S p a j q, hS p hp a j⟩ : DifferentialForm I M 2) else 0) =
      ⟨fun q => S p a j q, hS p hp a j⟩ := dite_eq_left hp
  exact congrArg (fun s : DifferentialForm I M 2 => s q) h

/-- **Global cut-off forms of a jointly smooth coefficient family.** If the
coefficients `C p a j` are jointly smooth over the open set `D` of pairs and the
compact set `Kc` of base points satisfies `Kc ×ˢ tsupport χ ⊆ D` for a smooth
compactly supported cutoff `χ`, then on an open neighbourhood `V` of `Kc` all
cut-off coefficients `χ ^ (m + 1) • C p a j` are jointly smooth, and
`χ • C p a j`, `χ ^ 2 • C p a j` are global smooth two-forms. -/
theorem exists_jointCutoffCoefficientForms
    {D : Set (M × M)} (hD : IsOpen D)
    (C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    (hC : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    {Kc : Set M} (hKc : IsCompact Kc) (hKD : ∀ p ∈ Kc, ∀ q ∈ tsupport χ, (p, q) ∈ D) :
    ∃ V : Set M, IsOpen V ∧ Kc ⊆ V ∧ (∀ p ∈ V, ∀ q ∈ tsupport χ, (p, q) ∈ D) ∧
      (∀ m j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
        (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
          (⟨z.2, χ z.2 ^ (m + 1) • C z.1.1 z.1.2 j z.2⟩ :
            TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
              (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
        ((V ×ˢ (univ : Set (E [⋀^Fin 2]→L[ℝ] ℝ))) ×ˢ (univ : Set M))) ∧
      ∃ α β : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → DifferentialForm I M 2,
        (∀ p ∈ V, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (j : ℕ) (q : M),
          α p a j q = χ q • C p a j q) ∧
        (∀ p ∈ V, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (j : ℕ) (q : M),
          β p a j q = χ q ^ 2 • C p a j q) := by
  obtain ⟨V, V', hV, -, hKV, hχV', hVV'⟩ :=
    generalized_tube_lemma hKc hχc.isCompact hD (fun z hz => hKD z.1 hz.1 z.2 hz.2)
  have hVD : ∀ p ∈ V, ∀ q ∈ tsupport χ, (p, q) ∈ D :=
    fun p hp q hq => hVV' ⟨hp, hχV' hq⟩
  have hpow : ∀ n : ℕ, n ≠ 0 → ∀ j : ℕ,
      ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
        (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
          (⟨z.2, χ z.2 ^ n • C z.1.1 z.1.2 j z.2⟩ :
            TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
              (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
        ((V ×ˢ (univ : Set (E [⋀^Fin 2]→L[ℝ] ℝ))) ×ˢ (univ : Set M)) :=
    fun n hn j => contMDiffOn_cutoff_smul_joint hD (fun p a q => C p a j q) (hC j)
      (hχ.pow n) (fun p hp q hq => hVD p hp q (tsupport_pow_subset χ hn hq))
  obtain ⟨α, hα⟩ := exists_forms_of_contMDiff_slices (I := I) (V := V)
    (fun p a j q => χ q • C p a j q)
    (fun p hp a j => contMDiff_slice_of_joint (fun p a q => χ q • C p a j q)
      (contMDiffOn_cutoff_smul_joint hD (fun p a q => C p a j q) (hC j) hχ hVD) hp a)
  obtain ⟨β, hβ⟩ := exists_forms_of_contMDiff_slices (I := I) (V := V)
    (fun p a j q => χ q ^ 2 • C p a j q)
    (fun p hp a j => contMDiff_slice_of_joint (fun p a q => χ q ^ 2 • C p a j q)
      (hpow 2 two_ne_zero j) hp a)
  exact ⟨V, hV, hKV, hVD, fun m j => hpow (m + 1) (Nat.succ_ne_zero m) j, α, β, hα, hβ⟩

end IndexTheory.Analysis
