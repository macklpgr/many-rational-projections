/- Adapted from Astra, sum-difference-rational-complexity, Apache-2.0.
   Modified for this project. Shortened the padding to three times the degree. -/
import SlopesWord
/-! Coding signed words on the polynomial alphabet by distinct slots of the
actual tensor used by Lemmas D/E, even if every effective map coincides. -/
namespace SlopesFinite.Polynomial
open State
noncomputable section
variable {G : Type} [AddCommGroup G] {k : ℕ}

abbrev Alphabet (k : ℕ) := Option (Fin (k+2) ⊕ Fin k)
abbrev Tag (k n : ℕ) := Fin n → Fin (k+2)
abbrev Slot (L : ℕ) := Fin (L+1) ⊕ Fin L × Fin L

def letter (r : Fin k → G →+ G) : Alphabet k → G →+ G
  | none => AddMonoidHom.id G
  | some (.inl _) => -(AddMonoidHom.id G)
  | some (.inr i) => -(r i)

def plain (r : Fin k → G →+ G) : Option (Fin k) → G →+ G
  | none => AddMonoidHom.id G
  | some i => r i

def signed (s : Bool) (a : G →+ G) := if s then -a else a

theorem signed_prefix (r : Fin k → G →+ G) : ∀ (d : ℕ)
    (w : Word (Option (Fin k)) d) (s : Bool), ∃ v : Word (Alphabet k) (d+1),
    wordMap (letter r) (d+1) v = signed s (wordMap (plain r) d w) := by
  intro d
  induction d with
  | zero =>
    intro _ s
    cases s with
    | false => exact ⟨(none,(0:Fin 1)),rfl⟩
    | true => exact ⟨(some (.inl 0),(0:Fin 1)),rfl⟩
  | succ d ih =>
    rintro ⟨j,w⟩ s
    cases j with
    | none =>
      obtain ⟨v,hv⟩ := ih w s
      refine ⟨(none,v),?_⟩
      change (AddMonoidHom.id G).comp _ = signed s ((AddMonoidHom.id G).comp _)
      simpa only [AddMonoidHom.id_comp] using hv
    | some i =>
      obtain ⟨v,hv⟩ := ih w (!s)
      refine ⟨(some (.inr i),v),?_⟩
      change (-(r i)).comp (wordMap (letter r) (d+1) v) = signed s ((r i).comp _)
      rw [hv]
      cases s <;> ext x <;> simp [signed]

/-- One negative identity per padding letter. Correct the resulting sign
inside the prefix, freeing the padding from a parity restriction. -/
def pad {d : ℕ} : (n : ℕ) → Tag k n → Word (Alphabet k) d → Word (Alphabet k) (d+n)
  | 0, _, w => w
  | n+1, t, w => (some (.inl (t 0)), pad n (fun i => t i.succ) w)

theorem pad_value (r : Fin k → G →+ G) {d : ℕ} (w : Word (Option (Fin k)) d) :
    ∀ (n : ℕ) (s : Bool), ∃ v : Word (Alphabet k) (d+1), ∀ t : Tag k n,
      wordMap (letter r) (d+1+n) (pad n t v) = signed s (wordMap (plain r) d w) := by
  intro n
  induction n with
  | zero =>
    intro s
    obtain ⟨v,hv⟩ := signed_prefix r d w s
    exact ⟨v,fun _ => hv⟩
  | succ n ih =>
    intro s
    obtain ⟨v,hv⟩ := ih (!s)
    refine ⟨v, fun t => ?_⟩
    change (-(AddMonoidHom.id G)).comp
      (wordMap (letter r) (d+1+n) (pad n (fun i => t i.succ) v)) = _
    rw [hv]
    cases s <;> ext x <;> simp [signed]

theorem pad_tags {d : ℕ} : ∀ (n : ℕ) {t u : Tag k n} {x y : Word (Alphabet k) d},
    pad n t x = pad n u y → t = u := by
  intro n
  induction n with
  | zero => intro t u x y h; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro t u x y h
    change (_,pad n (fun i => t i.succ) x) = (_,pad n (fun i => u i.succ) y) at h
    have hx := congrArg Prod.fst h
    have ht := ih (congrArg Prod.snd h)
    funext i
    refine Fin.cases ?_ (fun j => congrFun ht j) i
    exact Sum.inl.inj (Option.some.inj hx)

theorem capacity (k d L : ℕ) (hd : 0 < d) (hL : L ≤ 2^d*(k+1)^d) :
    L+1+L*L ≤ (k+2)^(3*d) := by
  let n := 2*(k+1)
  have ha : L ≤ n^d := by simpa [n,mul_pow] using hL
  have hbase : n+1+n*n ≤ (k+2)^3 := by
    unfold n
    nlinarith [show 0 ≤ k^3 from Nat.zero_le _, Nat.zero_le (k^2)]
  calc
    _ ≤ n^d + (1:ℕ)^d + (n*n)^d := by
      rw [one_pow,mul_pow n n]
      exact Nat.add_le_add (Nat.add_le_add_right ha 1) (Nat.mul_le_mul ha ha)
    _ ≤ (n+1)^d + (n*n)^d := Nat.add_le_add_right
      (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hd.ne') _
    _ ≤ (n+1+n*n)^d := pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hd.ne'
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left hbase _

theorem slot_tags (k d L : ℕ) (hd : 0 < d) (hL : L ≤ 2^d*(k+1)^d) :
    Nonempty (Slot L ↪ Tag k (3*d)) := by
  have hc : Fintype.card (Slot L) ≤ Fintype.card (Tag k (3*d)) := by
    simpa [Slot,Tag,Fintype.card_fun] using capacity k d L hd hL
  let e : Fin (Fintype.card (Slot L)) ↪ Fin (Fintype.card (Tag k (3*d))) := ⟨Fin.castLE hc,fun _ _ eq => Fin.ext (congrArg (fun (j : Fin (Fintype.card (Tag k (3*d)))) => j.val) eq)⟩
  exact ⟨(Fintype.equivFin _).toEmbedding.trans (e.trans (Fintype.equivFin _).symm.toEmbedding)⟩

theorem signed_slots (r : Fin k → G →+ G) (d L : ℕ) (hd : 0 < d)
    (hL : L ≤ 2^d*(k+1)^d) (a : Slot L → G →+ G)
    (rep : ∀ i, ∃ w : Word (Option (Fin k)) d, ∃ s, signed s (wordMap (plain r) d w) = a i) :
    ∃ f : Slot L ↪ Word (Alphabet k) (4*d+1), ∀ i, wordMap (letter r) (4*d+1) (f i) = a i := by
  obtain ⟨tag⟩ := slot_tags k d L hd hL
  have hs (i : Slot L) : ∃ v : Word (Alphabet k) (d+1), ∀ t : Tag k (3*d),
      wordMap (letter r) (d+1+3*d) (pad (3*d) t v) = a i := by
    obtain ⟨w,s,hw⟩ := rep i
    obtain ⟨v,hv⟩ := pad_value r w (3*d) s
    exact ⟨v,fun t => (hv t).trans hw⟩
  choose v hv using hs
  have hlen : 4*d+1 = (d+1)+3*d := by omega
  rw [hlen]
  exact ⟨⟨fun i => pad (3*d) (tag i) (v i),fun i j e => tag.injective (pad_tags (3*d) e)⟩,
    fun i => hv i (tag i)⟩

end
end SlopesFinite.Polynomial
