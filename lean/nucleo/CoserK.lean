import VentanaK

/-!
# Del lenguaje concatenado a un corte efectivo

Se verifican pares de rótulos. El primero pertenece al diccionario del
caso, el segundo al diccionario de todos los dominios. Si la primera
lengua acepta el prefijo ya leído, un 3 puede servir de separador o
continuar dentro del primer tramo.
-/
namespace Particion592.Nucleo

structure Molde where
  n : Nat
  a : Nat
  b : Nat
  sig : Terna
  test : Nat

def usaUnion (T : Lote) (j x y z : Nat) :=
  j<T.k && campo T.p.a j == negado x && campo T.p.b j == y && campo T.p.c j == z

def permiteFin (z : Option Nat) (x y : Nat) :=
  !(y.testBit 0) || (z.isNone && x.testBit 0)

def permitePaso (T : Lote) (z : Option Nat) (x h a b j : Nat) : Bool :=
  match z with
  | none => a==b
  | some w => if h=3 ∧ x.testBit 0 then usaUnion T j a b w else a==b

def unido (V W : Ventana) (T : Lote) (z : Option Nat) (f : Molde) (i : Nat) :=
  let x := campo f.a i
  let y := campo f.b i
  V.incluye x && W.incluye y && permiteFin z x y &&
  tresVeces (fun h =>
    let j := campo (f.sig.vez h) i
    j<f.n && V.salto x h==campo f.a j &&
      permitePaso T z x h (W.salto y h) (campo f.b j) (campo f.test i))

def pega (V W : Ventana) (T : Lote) (z : Option Nat) (f : Molde) :=
  0<f.n && (List.range f.n).all (unido V W T z f)

def Sufijo (A : Mundo) (z : Option Nat) (w : List Nat) : Prop :=
  match z with
  | none => w=[]
  | some q => ∃ t, w=3::t ∧ A.acepta q t=true ∧ ternaria t

def Corta (B A : Mundo) (z : Option Nat) (x y : Nat) :=
  ∀ w, ternaria w → A.acepta y w → ∃ p u, w=p++u ∧
    B.acepta x p=true ∧ ternaria p ∧ Sufijo A z u

variable {A B : Mundo} {V W : Ventana} {f : Molde} {T : Lote} {z : Option Nat}
  {x y h i j r : Nat} {w : List Nat}

theorem uso (p : Lote.vale A T) (e : usaUnion T i x y r) (v : ternaria w)
    (a : A.acepta x w) : A.acepta y w ∨ A.acepta r w := by
  simp only [usaUnion,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  obtain ⟨⟨⟨h,u⟩,l⟩,t⟩ := e
  have g := p i h
  rw [u,l,t] at g
  exact disyuntiva g v a

theorem permite (p : Lote.vale A T) (e : permitePaso T z r h x y i)
    (v : ternaria w) (a : A.acepta x w) :
    A.acepta y w ∨ (r.testBit 0 ∧ Sufijo A z (h::w)) := by
  cases z with
  | none =>
    rw [permitePaso] at e
    exact .inl ((eq_of_beq e) ▸ a)
  | some q =>
    rw [permitePaso] at e
    split at e
    · next g =>
      obtain ⟨rfl,h⟩ := g
      exact (uso p e v a).imp_right (fun u => ⟨h,w,rfl,u,v⟩)
    exact .inl ((eq_of_beq e) ▸ a)

theorem corte_molde (d : Fidedigna V B) (g : Fidedigna W A) (p : Lote.vale A T)
    (e : pega V W T z f) (hi : i<f.n) :
    Corta B A z (campo f.a i) (campo f.b i) := by
  intro w v a
  obtain ⟨_,u⟩ := Bool.and_eq_true_iff.mp e
  induction w generalizing i with
  | nil =>
    have k := List.all_eq_true.mp u _ (List.mem_range.mpr hi)
    simp only [unido,Bool.and_eq_true] at k
    have b := k.1.2
    change (campo f.b i).testBit 0=true at a
    simp only [permiteFin,a,Bool.not_true,Bool.false_or,Bool.and_eq_true] at b
    cases z with
    | none => exact ⟨[],[],rfl,b.2,by simp [ternaria],rfl⟩
    | some => simp at b
  | cons h w ih =>
    obtain ⟨hh,hw⟩ := romper v
    have k := List.all_eq_true.mp u _ (List.mem_range.mpr hi)
    simp only [unido,Bool.and_eq_true] at k
    have r := para_tres k.2 hh.1 hh.2
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at r
    obtain ⟨⟨r1,r2⟩,r3⟩ := r
    rw [Mundo.acepta,← g _ k.1.1.2 h hh.1 hh.2] at a
    rcases permite p r3 hw a with b|⟨b,t⟩
    · obtain ⟨s,t,rfl,hb,vs,c⟩ := ih r1 hw b
      refine ⟨h::s,t,rfl,?_,List.forall_mem_cons.mpr ⟨hh,vs⟩,c⟩
      rw [Mundo.acepta,← d _ k.1.1.1 h hh.1 hh.2,r2]
      exact hb
    exact ⟨[],_,rfl,b,by simp [ternaria],t⟩

end Particion592.Nucleo
#print axioms Particion592.Nucleo.corte_molde
