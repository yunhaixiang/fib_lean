import Mathlib

def fib : Nat -> Nat
| 0 => 0
| 1 => 1
| n + 2 => fib (n + 1) + fib (n)

#eval fib 10

example : 3 ∣ 12 := by
  change ∃ k, 12 = 3 * k
  exact ⟨4, rfl⟩

example : Nat.gcd 12 18 = 6 := by
  rfl
#eval Nat.gcd 12 18


-- Bezout identities need integer coefficients in general.
example : ∃ x y : Int, (Nat.gcd 12 18 : Int) = x * 12 + y * 18 := by
  refine ⟨-1, 1, ?_⟩
  calc
    (Nat.gcd 12 18 : Int) = (6 : Int) := by norm_num
    _ = (-1 : Int) * 12 + 1 * 18 := by norm_num

theorem bezout (a b : Nat) : ∃ x y : Int, (Nat.gcd a b : Int) = x * a + y * b := by
  refine ⟨a.gcdA b, a.gcdB b, ?_⟩
  -- `Nat.gcd_eq_gcd_ab` gives the Bezout identity with coefficients `gcdA` and `gcdB`.
  calc
    (Nat.gcd a b : Int) = (a : Int) * a.gcdA b + (b : Int) * a.gcdB b := Nat.gcd_eq_gcd_ab a b
    _ = a.gcdA b * a + a.gcdB b * b := by ring

open Matrix

def A : Matrix (Fin 2) (Fin 2) Nat := !![1, 1; 1, 0]

theorem fib_matrix_pow_succ (n : Nat) :
    A ^ (n + 1) = !![fib (n + 2), fib (n + 1); fib (n + 1), fib n] := by
  induction n with
  | zero =>
      simp [A, fib]
  | succ n ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i
      · fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two, fib, add_comm, add_left_comm]
      · fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two, fib, add_comm, add_left_comm]

def AMod (d : Nat) : Matrix (Fin 2) (Fin 2) (ZMod d) := !![1, 1; 1, 0]

theorem fib_matrix_pow_succ_mod (d n : Nat) :
    AMod d ^ (n + 1) =
      !![(fib (n + 2) : ZMod d), fib (n + 1); fib (n + 1), fib n] := by
  induction n with
  | zero =>
      simp [AMod, fib]
  | succ n ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i
      · fin_cases j <;>
          simp [AMod, Matrix.mul_apply, Fin.sum_univ_two, fib, add_comm, add_left_comm]
      · fin_cases j <;>
          simp [AMod, Matrix.mul_apply, Fin.sum_univ_two, fib, add_comm, add_left_comm]

theorem fib_matrix_pow_mod {d m : Nat} (hm : 0 < m) :
    AMod d ^ m = !![(fib (m + 1) : ZMod d), fib m; fib m, fib (m - 1)] := by
  cases m with
  | zero =>
      cases Nat.not_lt_zero _ hm
  | succ n =>
      simpa [Nat.succ_eq_add_one] using fib_matrix_pow_succ_mod d n

theorem lowerLeft_diagonal_pow_zero {R : Type*} [Semiring R] (a b : R) (k : Nat) :
    (((!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) R) ^ k) 1 0) = 0 := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [pow_succ]
      simp [Matrix.mul_apply, Fin.sum_univ_two, ih]

theorem lowerLeft_diagonal_zpow_zero {R : Type*} [CommRing R] (v : Fin 2 → R) (k : Int) :
    ((Matrix.diagonal v ^ k : Matrix (Fin 2) (Fin 2) R) 1 0) = 0 := by
  cases k with
  | ofNat n =>
      have hdiag : Matrix.diagonal v = !![v 0, 0; 0, v 1] := by
        ext i j
        fin_cases i
        · fin_cases j <;> simp [Matrix.diagonal]
        · fin_cases j <;> simp [Matrix.diagonal]
      rw [hdiag]
      exact lowerLeft_diagonal_pow_zero (v 0) (v 1) n
  | negSucc n =>
      have hpow : Matrix.diagonal v ^ (n + 1) = Matrix.diagonal (fun i => v i ^ (n + 1)) := by
        simpa using ((Matrix.diagonalRingHom (Fin 2) R).map_pow v (n + 1)).symm
      rw [zpow_negSucc, hpow, Matrix.inv_diagonal]
      simp [Matrix.diagonal]

theorem fib_dvd_of_dvd {n m : Nat} (h : n ∣ m) : fib n ∣ fib m := by
  rcases h with ⟨k, rfl⟩
  cases n with
  | zero =>
      simp [fib]
  | succ n =>
      cases k with
      | zero =>
          simp [fib]
      | succ k =>
          let d := fib (n + 1)
          have hdiag :
              AMod d ^ (n + 1) =
                !![(fib (n + 2) : ZMod d), 0; 0, fib n] := by
            simpa [d] using fib_matrix_pow_succ_mod d n
          have hoff :
              ((AMod d ^ ((n + 1) * (k + 1))) 1 0) = 0 := by
            rw [pow_mul, hdiag]
            exact lowerLeft_diagonal_pow_zero (fib (n + 2) : ZMod d) (fib n : ZMod d) (k + 1)
          have hentry :
              ((AMod d ^ ((n + 1) * (k + 1))) 1 0) =
                (fib ((n + 1) * (k + 1)) : ZMod d) := by
            have hpos : 0 < (n + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
            simpa [d] using congrArg (fun M => M 1 0) (fib_matrix_pow_mod (d := d) hpos)
          have hzero : (fib ((n + 1) * (k + 1)) : ZMod d) = 0 := by
            rw [← hentry]
            exact hoff
          simpa [d] using (ZMod.natCast_eq_zero_iff (fib ((n + 1) * (k + 1))) d).mp hzero

theorem fib_eq_natFib : ∀ n : Nat, fib n = Nat.fib n
  | 0 => by simp [fib, Nat.fib_zero]
  | 1 => by simp [fib, Nat.fib_one]
  | n + 2 => by
      rw [fib, fib_eq_natFib (n + 1), fib_eq_natFib n, Nat.fib_add_two, add_comm]

theorem lowerLeft_diagonal_unit_combo_zero {R : Type*} [CommRing R]
    (u v : (Fin 2 → R)ˣ) (x y : Int) :
    ((((Units.map (Matrix.diagonalRingHom (Fin 2) R) u) ^ x *
        (Units.map (Matrix.diagonalRingHom (Fin 2) R) v) ^ y :
          Units (Matrix (Fin 2) (Fin 2) R)) :
      Matrix (Fin 2) (Fin 2) R) 1 0) = 0 := by
  let F : (Fin 2 → R)ˣ →* (Matrix (Fin 2) (Fin 2) R)ˣ :=
    Units.map (Matrix.diagonalRingHom (Fin 2) R)
  calc
    ((((F u) ^ x * (F v) ^ y : Units (Matrix (Fin 2) (Fin 2) R)) :
      Matrix (Fin 2) (Fin 2) R) 1 0)
      = (((F (u ^ x * v ^ y) : Units (Matrix (Fin 2) (Fin 2) R)) :
          Matrix (Fin 2) (Fin 2) R) 1 0) := by
            rw [← map_zpow, ← map_zpow, ← map_mul]
    _ = 0 := by
      change (((Matrix.diagonal (((u ^ x) * (v ^ y) : (Fin 2 → R)ˣ) : Fin 2 → R)) :
        Matrix (Fin 2) (Fin 2) R) 1 0) = 0
      simp [Matrix.diagonal]

theorem fib_gcd (m n : Nat) : Nat.gcd (fib m) (fib n) = fib (Nat.gcd m n) := by
  apply Nat.dvd_antisymm
  · rcases m.eq_zero_or_pos with rfl | hm
    · simp [fib]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [fib]
    let d := Nat.gcd (fib m) (fib n)
    have hdm : d ∣ fib m := Nat.gcd_dvd_left (fib m) (fib n)
    have hdn : d ∣ fib n := Nat.gcd_dvd_right (fib m) (fib n)
    have hdet : IsUnit (Matrix.det (AMod d)) := by
      simp [AMod, Matrix.det_fin_two_of]
    let uA : (Matrix (Fin 2) (Fin 2) (ZMod d))ˣ := Matrix.nonsingInvUnit (AMod d) hdet
    let F : (Fin 2 → ZMod d)ˣ →* (Matrix (Fin 2) (Fin 2) (ZMod d))ˣ :=
      Units.map (Matrix.diagonalRingHom (Fin 2) (ZMod d))
    have hm0 : (fib m : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (fib m) d).2 hdm
    have hn0 : (fib n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (fib n) d).2 hdn
    have hdiagm_box : AMod d ^ m = !![(fib (m + 1) : ZMod d), 0; 0, fib (m - 1)] := by
      simpa [hm0] using fib_matrix_pow_mod (d := d) hm
    have hdiagn_box : AMod d ^ n = !![(fib (n + 1) : ZMod d), 0; 0, fib (n - 1)] := by
      simpa [hn0] using fib_matrix_pow_mod (d := d) hn
    have hdiagm : AMod d ^ m =
        Matrix.diagonal ![(fib (m + 1) : ZMod d), fib (m - 1)] := by
      calc
        AMod d ^ m = !![(fib (m + 1) : ZMod d), 0; 0, fib (m - 1)] := hdiagm_box
        _ = Matrix.diagonal ![(fib (m + 1) : ZMod d), fib (m - 1)] := by
          ext i j
          fin_cases i
          · fin_cases j <;> simp [Matrix.diagonal]
          · fin_cases j <;> simp [Matrix.diagonal]
    have hdiagn : AMod d ^ n =
        Matrix.diagonal ![(fib (n + 1) : ZMod d), fib (n - 1)] := by
      calc
        AMod d ^ n = !![(fib (n + 1) : ZMod d), 0; 0, fib (n - 1)] := hdiagn_box
        _ = Matrix.diagonal ![(fib (n + 1) : ZMod d), fib (n - 1)] := by
          ext i j
          fin_cases i
          · fin_cases j <;> simp [Matrix.diagonal]
          · fin_cases j <;> simp [Matrix.diagonal]
    have hum_raw :
        (((uA ^ m : Units (Matrix (Fin 2) (Fin 2) (ZMod d))) :
          Matrix (Fin 2) (Fin 2) (ZMod d))) =
            Matrix.diagonal ![(fib (m + 1) : ZMod d), fib (m - 1)] := by
      simpa [uA, Matrix.nonsingInvUnit] using hdiagm
    have hun_raw :
        (((uA ^ n : Units (Matrix (Fin 2) (Fin 2) (ZMod d))) :
          Matrix (Fin 2) (Fin 2) (ZMod d))) =
            Matrix.diagonal ![(fib (n + 1) : ZMod d), fib (n - 1)] := by
      simpa [uA, Matrix.nonsingInvUnit] using hdiagn
    let um : (Fin 2 → ZMod d)ˣ :=
      (Matrix.isUnit_diagonal.mp (hum_raw ▸ (uA ^ m).isUnit)).unit
    let un : (Fin 2 → ZMod d)ˣ :=
      (Matrix.isUnit_diagonal.mp (hun_raw ▸ (uA ^ n).isUnit)).unit
    have hum : uA ^ m = F um := by
      apply Units.ext
      calc
        (((uA ^ m : Units (Matrix (Fin 2) (Fin 2) (ZMod d))) :
          Matrix (Fin 2) (Fin 2) (ZMod d))) =
            Matrix.diagonal ![(fib (m + 1) : ZMod d), fib (m - 1)] := hum_raw
        _ = ((F um : Units (Matrix (Fin 2) (Fin 2) (ZMod d))) :
              Matrix (Fin 2) (Fin 2) (ZMod d)) := by
              simp [F, um, Matrix.diagonal]
    have hun : uA ^ n = F un := by
      apply Units.ext
      calc
        (((uA ^ n : Units (Matrix (Fin 2) (Fin 2) (ZMod d))) :
          Matrix (Fin 2) (Fin 2) (ZMod d))) =
            Matrix.diagonal ![(fib (n + 1) : ZMod d), fib (n - 1)] := hun_raw
        _ = ((F un : Units (Matrix (Fin 2) (Fin 2) (ZMod d))) :
              Matrix (Fin 2) (Fin 2) (ZMod d)) := by
              simp [F, un, Matrix.diagonal]
    obtain ⟨x, y, hbez⟩ := bezout m n
    have hg0 :
        (((uA ^ (Nat.gcd m n : Int) : Units (Matrix (Fin 2) (Fin 2) (ZMod d))) :
          Matrix (Fin 2) (Fin 2) (ZMod d)) 1 0) = 0 := by
      rw [hbez, _root_.zpow_add, _root_.zpow_mul', _root_.zpow_mul',
        _root_.zpow_natCast, _root_.zpow_natCast, hum, hun]
      simpa [F] using lowerLeft_diagonal_unit_combo_zero (R := ZMod d) um un x y
    have hgpos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
    have hentry :
        (((uA ^ (Nat.gcd m n : Int) : Units (Matrix (Fin 2) (Fin 2) (ZMod d))) :
          Matrix (Fin 2) (Fin 2) (ZMod d)) 1 0) =
            (fib (Nat.gcd m n) : ZMod d) := by
      simpa [uA] using congrArg (fun M => M 1 0) (fib_matrix_pow_mod (d := d) hgpos)
    have hzero : (fib (Nat.gcd m n) : ZMod d) = 0 := by
      calc
        (fib (Nat.gcd m n) : ZMod d) =
            (((uA ^ (Nat.gcd m n : Int) : Units (Matrix (Fin 2) (Fin 2) (ZMod d))) :
              Matrix (Fin 2) (Fin 2) (ZMod d)) 1 0) := by symm; exact hentry
        _ = 0 := hg0
    exact (ZMod.natCast_eq_zero_iff (fib (Nat.gcd m n)) d).1 hzero
  · exact Nat.dvd_gcd (fib_dvd_of_dvd (Nat.gcd_dvd_left m n)) (fib_dvd_of_dvd (Nat.gcd_dvd_right m n))

def main : IO Unit := do
  IO.println s!"fib 10 = {fib 10}"
