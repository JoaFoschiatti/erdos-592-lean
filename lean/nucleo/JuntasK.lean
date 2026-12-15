import TramosK
import PlacasK
namespace Particion592.Nucleo
variable {A : Mundo} {n i j a b c v w x y : Nat} {r : Red} {t s : Terna}

def alguno (n x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => alguno n x k ||| dig n k x

theorem alguno_bien (hi : i<n) (x w : Nat) :
    (alguno n x w).testBit i ↔ fila n i x % 2^w ≠ 0 := by
  have esp : (alguno n x w).testBit i ↔ ∃ j<w, (fila n i x).testBit j=true := by
    induction w with
    | zero => simp [alguno]
    | succ k ih =>
      rw [alguno,Nat.testBit_or,lee_dig hi,Bool.or_eq_true,ih]
      constructor
      · rintro (⟨j,h,u⟩|p)
        · exact ⟨j,by omega,u⟩
        exact ⟨k,by omega,p⟩
      rintro ⟨j,h,p⟩
      by_cases a : j=k
      · subst j;exact .inr p
      exact .inl ⟨j,by omega,p⟩
  rw [esp]
  constructor
  · rintro ⟨j,h,p⟩ e
    have u := congrArg (fun k : Nat => k.testBit j) e
    simp [h,p] at u
  intro ne
  apply Classical.byContradiction
  intro no
  apply ne
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.zero_testBit]
  by_cases h : j<w
  · have g : (fila n i x).testBit j=false := Bool.not_eq_true _ |>.mp
      (fun m => no ⟨j,h,m⟩)
    simp [g]
  simp [h]

def Ubica (n : Nat) (t : Terna) : Relacion :=
  fun a b c => ∃ i<n, fila n i t.a=a ∧ fila n i t.b=b ∧ fila n i t.c=c

def pequena (n : Nat) (t : Terna) :=
  corte n 28 t.a==t.a && corte n 28 t.b==t.b && corte n 28 t.c==t.c

structure TresCotas (n i : Nat) (t : Terna) : Prop where
  a : fila n i t.a<2^28
  b : fila n i t.b<2^28
  c : fila n i t.c<2^28

theorem pequena_bien (p : pequena n t) (hi : i<n) : TresCotas n i t := by
  simp only [pequena,Bool.and_eq_true,beq_iff_eq] at p
  exact ⟨ancho_columna hi p.1.1,ancho_columna hi p.1.2,ancho_columna hi p.2⟩

theorem algo (hi : i<n) (q : fila n i x<2^28) :
    (alguno n x 28).testBit i ↔ fila n i x≠0 := by
  rw [alguno_bien hi,Nat.mod_eq_of_lt q]

def cabeEn (n : Nat) (t s : Terna) (r : Red) :=
  contiene n 84 (t.unir n 28) (s.unir n 28) r

theorem cabe_en (h : cabeEn n t s r) (p : pequena n t) (hi : i<n)
    (u : TresCotas n i s) :
    Ubica n t (fila n i s.a) (fila n i s.b) (fila n i s.c) := by
  obtain ⟨j,hj,g⟩ := contiene_bien h _ hi
  simp only [Terna.unir,leer_empaque hi,leer_empaque hj] at g
  have z := pequena_bien p hj
  obtain ⟨k,e⟩ := extraer_pareja u.a z.a g
  obtain ⟨l,d⟩ := extraer_pareja u.b z.b e
  exact ⟨j,hj,k.symm,l.symm,d.symm⟩

def condicion (n v : Nat) (s t : Terna) : Terna :=
  ⟨elige n v s.a t.a,elige n v s.b t.b,elige n v s.c t.c⟩

theorem cabe_condicion (h : cabeEn n t (condicion n v s t) r)
    (p : pequena n t) (hi : i<n) (u : TresCotas n i s)
    (e : v.testBit i) : Ubica n t (fila n i s.a) (fila n i s.b) (fila n i s.c) := by
  have b := pequena_bien p hi
  have a : TresCotas n i (condicion n v s t) :=
    ⟨cota_elige hi v,cota_elige hi v,cota_elige hi v⟩
  have g := cabe_en h p hi a
  simpa only [condicion,lee_elige hi v u.a b.a,lee_elige hi v u.b b.b,
    lee_elige hi v u.c b.c,e,ite_true] using g

def registro (m k : Nat) (s t : Terna) :=
  ordenado m 5 && k≤tam m && pequena (tam m) s &&
  empaquetaFilas m k s.a==t.a && empaquetaFilas m k s.b==t.b &&
  empaquetaFilas m k s.c==t.c

theorem registrado {m k : Nat} (h : registro m k s t) (hi : i<k) :
    Ubica (tam m) s (campo t.a i) (campo t.b i) (campo t.c i) := by
  simp only [registro,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ord,le⟩,p⟩,a1⟩,a2⟩,a3⟩ := h
  have q := Nat.lt_of_lt_of_le hi le
  have u := pequena_bien p q
  have corte32 (x : Nat) (v : x<2^28) : x%2^32=x :=
    Nat.mod_eq_of_lt (Nat.lt_trans v (by decide : 2^28<2^32))
  rw [del_prefijo ord le hi a1,del_prefijo ord le hi a2,del_prefijo ord le hi a3,
    corte32 _ u.a,corte32 _ u.b,corte32 _ u.c]
  exact ⟨i,q,rfl,rfl,rfl⟩

end Particion592.Nucleo
#print axioms Particion592.Nucleo.registrado
