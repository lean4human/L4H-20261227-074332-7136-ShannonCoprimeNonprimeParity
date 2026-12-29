import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic
import Target

private def Shannon.eligible (xs : List ℕ) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ∉ xs ∧ Nat.Coprime (xs.sum + k) (xs.prod * k) ∧
    ¬ Nat.Prime (xs.sum + k) ∧ ¬ Nat.Prime (xs.prod * k)

private theorem Shannon.next_eligible {xs : List ℕ}
    (h : ∃ k, Shannon.eligible xs k) : Shannon.eligible xs (shannonNext xs) :=
  Nat.sInf_mem h

private theorem Shannon.next_singleton : shannonNext [1] = 8 := by
  have h8 : Shannon.eligible [1] 8 := by unfold Shannon.eligible; decide
  have hle : shannonNext [1] ≤ 8 := Nat.sInf_le h8
  have hnext := Shannon.next_eligible ⟨8, h8⟩
  have hno (k : ℕ) (hpos : 1 ≤ k) (hsmall : k < 8) : ¬ Shannon.eligible [1] k := by
    interval_cases k <;> unfold Shannon.eligible <;> decide
  exact le_antisymm hle (le_of_not_gt fun h => hno _ hnext.1 h hnext)

private theorem Shannon.candidate_exists (xs : List ℕ)
    (hs : 0 < xs.sum) (hp : 1 < xs.prod)
    (hc : Nat.Coprime xs.sum xs.prod) : ∃ k, Shannon.eligible xs k := by
  let s := xs.sum
  let p := xs.prod
  let m := 1 + s * (s + p)
  let k := p * m
  have hsp : 0 < s := hs
  have hpp : 1 < p := hp
  have hm : 1 < m := by
    have : 0 < s * (s + p) := Nat.mul_pos hsp (by omega)
    change 1 < 1 + s * (s + p)
    omega
  have hpk : p < k := by
    simpa [k] using Nat.mul_lt_mul_of_pos_left hm (show 0 < p by omega)
  have hunused : k ∉ xs := by
    intro hmem
    have hd : k ∣ p := List.dvd_prod hmem
    exact (not_le_of_gt hpk) (Nat.le_of_dvd (by omega) hd)
  have hsm : Nat.Coprime s m :=
    (Nat.coprime_add_mul_left_right s 1 (s + p)).mpr (Nat.coprime_one_right s)
  have hsk : Nat.Coprime s k := hc.mul_right hsm
  have hnewk : Nat.Coprime (s + k) k := Nat.coprime_add_self_left.mpr hsk
  have hnewp : Nat.Coprime (s + k) p := hnewk.coprime_dvd_right ⟨m, rfl⟩
  have hfactor : s + k = (s + p) * (1 + p * s) := by
    dsimp [k, m]
    ring
  have hsum : ¬ Nat.Prime (s + k) := by
    rw [hfactor]
    apply Nat.not_prime_mul
    · omega
    · have : 0 < p * s := Nat.mul_pos (by omega) hsp
      omega
  have hprod : ¬ Nat.Prime (p * k) := Nat.not_prime_mul (by omega) (by omega)
  exact ⟨k, by omega, hunused, hnewp.mul_right hnewk, hsum, hprod⟩

private theorem Shannon.parity_step (s p k : ℕ) (hs : s % 2 = 1)
    (hp : p % 2 = 0) (hc : Nat.Coprime (s + k) (p * k)) :
    (p * k) % 2 = 0 ∧ (s + k) % 2 = 1 ∧ k % 2 = 0 := by
  have hprod : (p * k) % 2 = 0 := by rw [Nat.mul_mod, hp]; simp
  have hsum : (s + k) % 2 = 1 := by
    by_contra h
    have he : (s + k) % 2 = 0 := by omega
    have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero he) (Nat.dvd_of_mod_eq_zero hprod)
    rw [show Nat.gcd (s + k) (p * k) = 1 from hc] at hd
    exact (by decide : ¬ 2 ∣ (1 : ℕ)) hd
  have h_add := Nat.add_mod s k 2
  rw [hs, hsum] at h_add
  exact ⟨hprod, hsum, by omega⟩

private def Shannon.invariant (n : ℕ) : Prop :=
  let xs := shannonPrefix n
  0 < xs.sum ∧ 1 < xs.prod ∧ Nat.Coprime xs.sum xs.prod ∧
    xs.prod % 2 = 0 ∧ xs.sum % 2 = 1 ∧ shannonTerm n % 2 = 0

private theorem Shannon.invariant_all (n : ℕ) : Shannon.invariant (n + 2) := by
  induction n with
  | zero =>
    have hprefix : shannonPrefix 2 = [8, 1] := by
      change shannonNext [1] :: [1] = [8, 1]
      rw [Shannon.next_singleton]
    change Shannon.invariant 2
    unfold Shannon.invariant shannonTerm
    rw [hprefix]
    decide
  | succ n ih =>
    let xs := shannonPrefix (n + 2)
    let k := shannonNext xs
    have hinv : 0 < xs.sum ∧ 1 < xs.prod ∧ Nat.Coprime xs.sum xs.prod ∧
        xs.prod % 2 = 0 ∧ xs.sum % 2 = 1 ∧ shannonTerm (n + 2) % 2 = 0 := ih
    obtain ⟨hs, hp, hc, hpe, hso, _⟩ := hinv
    obtain ⟨hk, _, hn, _, _⟩ := Shannon.next_eligible (Shannon.candidate_exists xs hs hp hc)
    change 1 ≤ k at hk
    change Nat.Coprime (xs.sum + k) (xs.prod * k) at hn
    have hnew := Shannon.parity_step xs.sum xs.prod k hso hpe hn
    have hprefix : shannonPrefix (n + 1 + 2) = k :: xs := rfl
    unfold Shannon.invariant shannonTerm
    rw [hprefix]
    simp only [List.sum_cons, List.prod_cons, List.headD_cons, Nat.add_comm k, Nat.mul_comm k]
    exact ⟨by omega, by nlinarith, hn, hnew⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 k]
  exact (Shannon.invariant_all k).2.2.2
