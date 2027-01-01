import IndexTheory.Geometry.ExteriorCollarNormal

/-! # The outward normal pairs positively with the actual radial direction -/
noncomputable section
open Set Manifold Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace IndexTheory
variable {n : ℕ} {M L : Type*}
  [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin n)) L]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  {K : Set M}

/-- The actual radial tangent of the end chart differentiates the actual collar
radius to one. No independent transversality or sign premise is required. -/
theorem mfderiv_exteriorCollarRadius_radial
    (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (p : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) (L × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source)
    (hp : ∀ (z : L) (r : ℝ) (hr : 0 < r),
      p (z, r) = (e (z, ⟨r, by exact hr.le⟩) : M))
    (z : L) {r : ℝ} (hr : 0 < r) :
    (mfderiv (𝓡 (n + 1)) 𝓘(ℝ) (exteriorCollarRadius e) (p (z, r))
      (mfderiv ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) p (z,r) (0,1)) : ℝ) = (1 : ℝ) := by
  have hs : (z,r) ∈ p.source := hsource ⟨mem_univ z,hr⟩
  have he : (p.symm ∘ p : L × ℝ → L × ℝ) =ᶠ[𝓝 (z,r)] id := by
    filter_upwards [p.open_source.mem_nhds hs] with w hw
    exact p.left_inv hw
  have hc := mfderiv_comp (z,r)
    (p.symm.mdifferentiableAt (by simp) (p.map_source hs))
    (p.mdifferentiableAt (by simp) hs)
  rw [he.mfderiv_eq, mfderiv_id] at hc
  have hv := congrArg (fun A => A (0, (1 : ℝ))) hc
  rw [(mfderiv_exteriorCollarRadius e hzero p hsource hp z hr).2.1]
  change (mfderiv (𝓡 (n+1)) ((𝓡 n).prod 𝓘(ℝ)) p.symm (p (z,r))
    (mfderiv ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n+1)) p (z,r) (0,1))).2 = 1
  exact (congrArg Prod.snd hv).symm

/-- For any smooth positive metric, the outward level normal has strictly
positive pairing with the actual end-chart radial tangent. -/
theorem levelSetOutwardNormal_inner_exteriorCollar_radial_pos
    [IsManifold (𝓡 (n + 1)) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 (n + 1)) M)
    (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (p : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) (L × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source)
    (hp : ∀ (z : L) (r : ℝ) (hr : 0 < r),
      p (z, r) = (e (z, ⟨r, by exact hr.le⟩) : M))
    (z : L) {r : ℝ} (hr : 0 < r) :
    0 < g.inner (p (z,r)) (levelSetOutwardNormal g (exteriorCollarRadius e) (p (z,r)))
      (mfderiv ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) p (z,r) (0,1)) := by
  have hreg := (mfderiv_exteriorCollarRadius e hzero p hsource hp z hr).2.2
  have hpos : 0 < normGradSqFun g (exteriorCollarRadius e) (p (z,r)) :=
    lt_of_le_of_ne (normGradSqFun_nonneg g (exteriorCollarRadius e) (p (z,r)))
      (Ne.symm (mt normGradSqFun_eq_zero_iff.mp hreg))
  rw [levelSetOutwardNormal_inner]
  have hd : mvfderiv (I := 𝓡 (n+1)) (exteriorCollarRadius e) (p (z,r))
      (mfderiv ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n+1)) p (z,r) (0,1)) = (1 : ℝ) :=
    mfderiv_exteriorCollarRadius_radial e hzero p hsource hp z hr
  rw [hd,mul_one]
  exact inv_pos.mpr (Real.sqrt_pos.mpr hpos)

end IndexTheory
