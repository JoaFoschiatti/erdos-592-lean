import KMinPaso

/-!
# Una cota inferior mediante un potencial

Cada acción cierra al menos un tramo. Su coste bruto es el número de
tramos que cierra menos uno. Las desigualdades locales entre valores del
potencial se suman a lo largo del registro.
-/
namespace Particion592.Reflejo.Minimo
variable {x y z : Actor} {s : Diario} {h i j k a b c m n : Nat} {W w : List Nat}

private theorem cierra_una
    {u v : Actor} (todos : ∀ r : Actor, r=x ∨ r=y ∨ r=u ∨ r=v)
    (cam : cambios ((z,h)::s))
    (p : cierra m=0 → ∃ f q, observar x y s=(z,f)::q)
    (q : cierra n=0 → ∃ f q, observar u v s=(z,f)::q) :
    0<cierra m+cierra n := by
  apply Classical.byContradiction
  intro g
  obtain ⟨f,l,hl⟩ := p (by omega)
  obtain ⟨d,t,ht⟩ := q (by omega)
  cases s with
  | nil => contradiction
  | cons r s =>
    have ne : z≠r.1 := cam.1
    rcases todos r.1 with e|e|e|e
    · have ap : r=(z,f) := (List.cons.inj (show r::observar x y s=(z,f)::l by
        simpa [observar,e] using hl)).1
      exact ne (congrArg Prod.fst ap.symm)
    · have ap : r=(z,f) := (List.cons.inj (show r::observar x y s=(z,f)::l by
        simpa [observar,e] using hl)).1
      exact ne (congrArg Prod.fst ap.symm)
    · have ap : r=(z,d) := (List.cons.inj (show r::observar u v s=(z,d)::t by
        simpa [observar,e] using ht)).1
      exact ne (congrArg Prod.fst ap.symm)
    · have ap : r=(z,d) := (List.cons.inj (show r::observar u v s=(z,d)::t by
        simpa [observar,e] using ht)).1
      exact ne (congrArg Prod.fst ap.symm)

abbrev Valor := Nat → Nat → Nat → Nat

structure Potencial (W : List Nat) (F : Valor) : Prop where
  izq : ∀ {a b c h m n : Nat}, a ≤ 2*W.length → b ≤ 2*W.length → c ≤ 2*W.length →
    0<h → h≤3 → m<4 → n<4 → 0<cierra m+cierra n →
    permiso W 0 1 0 h m a → permiso W 0 2 0 h n b →
    F a b c+1 ≤ F (a+avance m) (b+avance n) c + cierra m + cierra n
  medio : ∀ {a b c h m n : Nat}, a ≤ 2*W.length → b ≤ 2*W.length → c ≤ 2*W.length →
    0<h → h≤3 → m<4 → n<4 → 0<cierra m+cierra n →
    permiso W 0 1 1 h m a → permiso W 1 2 1 h n c →
    F a b c+1 ≤ F (a+avance m) b (c+avance n) + cierra m + cierra n
  der : ∀ {a b c h m n : Nat}, a ≤ 2*W.length → b ≤ 2*W.length → c ≤ 2*W.length →
    0<h → h≤3 → m<4 → n<4 → 0<cierra m+cierra n →
    permiso W 0 2 2 h m b → permiso W 1 2 2 h n c →
    F a b c+1 ≤ F a (b+avance m) (c+avance n) + cierra m + cierra n

variable {F : Valor}

theorem cota (p : Potencial W F) (cam : cambios s) (ran : Rango s)
    (l : Cuenta W 0 1 s i a) (r : Cuenta W 0 2 s j b) (t : Cuenta W 1 2 s k c) :
    F a b c + s.length + i+j+k ≤
    F (2*W.length) (2*W.length) (2*W.length) + 3*W.length := by
  induction s generalizing i j k a b c with
  | nil =>
    obtain ⟨rfl,rfl⟩ := al_final l
    obtain ⟨rfl,rfl⟩ := al_final r
    obtain ⟨rfl,rfl⟩ := al_final t
    simp only [List.length_nil];omega
  | cons v s ih =>
    obtain ⟨z,h⟩ := v
    obtain ⟨hi,hs⟩ : 1≤h ∧ h≤3 := ran _ List.mem_cons_self
    have cm : cambios s := by cases s with | nil => trivial | cons => exact cam.2
    have rn : Rango s := fun _ e => ran _ (List.mem_cons_of_mem _ e)
    rw [List.length_cons]
    rcases (show ∀ z : Actor, z=0 ∨ z=1 ∨ z=2 by decide) z with rfl|rfl|rfl
    · obtain ⟨m,em,pm,l',wm⟩ := pasar l (.inl rfl) hi hs
      obtain ⟨n,en,pn,r',wn⟩ := pasar r (.inl rfl) hi hs
      have t' := otra t (by decide) (by decide)
      have fee := cierra_una (by decide) cam wm wn
      have move := p.izq l.limite r.limite t.limite hi hs em en fee pm pn
      have tail := ih cm rn l' r' t'
      omega
    · obtain ⟨m,em,pm,l',wm⟩ := pasar l (.inr rfl) hi hs
      obtain ⟨n,en,pn,t',wn⟩ := pasar t (.inl rfl) hi hs
      have r' := otra r (by decide) (by decide)
      have fee := cierra_una (by decide) cam wm wn
      have move := p.medio l.limite r.limite t.limite hi hs em en fee pm pn
      have tail := ih cm rn l' r' t'
      omega
    · obtain ⟨m,em,pm,r',wm⟩ := pasar r (.inr rfl) hi hs
      obtain ⟨n,en,pn,t',wn⟩ := pasar t (.inr rfl) hi hs
      have l' := otra l (by decide) (by decide)
      have fee := cierra_una (by decide) cam wm wn
      have move := p.der l.limite r.limite t.limite hi hs em en fee pm pn
      have tail := ih cm rn l' r' t'
      omega

def conBordes (w : List Nat) := [4,4] ++ w ++ [4,4]

theorem inferior {D : Nat} (p : Potencial (conBordes w) F)
    (tam : 4 ≤ w.length) (ini : F 0 0 0 = 18)
    (fin : let b := 2*(conBordes w).length; F b b b = 0)
    (e : realizable w D) : 15 ≤ D := by
  obtain ⟨s,cam,ran,v,q⟩ := e
  have g := cota p cam ran (al_inicio (v 0 1 (by decide)) ran)
    (al_inicio (v 0 2 (by decide)) ran) (al_inicio (v 1 2 (by decide)) ran)
  dsimp only at fin
  rw [fin,ini] at g
  simp only [conBordes,List.length_append,List.length_cons,List.length_nil] at g
  unfold coste at q
  omega

end Particion592.Reflejo.Minimo
#print axioms Particion592.Reflejo.Minimo.inferior
