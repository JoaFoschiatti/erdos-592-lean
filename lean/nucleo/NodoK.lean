import PlanoK

/-!
# Tabla finita de sufijos y giros

El código reúne cuatro datos pequeños, cuatro bits de control, la
dirección de la cola y dos indicadores de terminación. El programa se
asocia a la tabla por recursión en su sintaxis. No hay que suponer que
el grafo de direcciones sea acíclico.
-/
namespace Particion592.Nucleo

structure Nodo where
  codigo : Nat
  cuerpo : Nat
  una : Nat
  dos : Nat

def Nodo.oferta (x : Nodo) : Oferta :=
  ⟨x.codigo.testBit 26,x.codigo.testBit 27,x.cuerpo,x.una,x.dos⟩

def Nodo.tipo (x : Nodo) := zona 0 2 x.codigo
def Nodo.cota (x : Nodo) := zona 2 2 x.codigo + 1
def Nodo.cola (x : Nodo) := zona 12 14 x.codigo
def Nodo.vuelta (x : Nodo) : Vuelta :=
  ⟨x.cota,zona 4 2 x.codigo + 1,zona 6 2 x.codigo + 1,
   x.codigo.testBit 8,x.codigo.testBit 9,x.codigo.testBit 10,x.codigo.testBit 11⟩

abbrev Memoria := Nat → Nodo

def Escribe (n : Nat) (T : Memoria) : Guion → Nat → Prop
  | .fin,i => i<n ∧ (T i).tipo=0
  | .fija c s,i => i<n ∧ (T i).tipo=1 ∧ (T i).cota=c ∧ Escribe n T s (T i).cola
  | .giro v s,i => i<n ∧ (T i).tipo=2 ∧ (T i).vuelta=v ∧ Escribe n T s (T i).cola

def Asociacion (n : Nat) (T : Memoria) : Asocia :=
  fun l x => ∃ i, Escribe n T l i ∧ (T i).oferta=x

def GiraA (n : Nat) (T : Memoria) (x y : Nodo) (p : Bool) :=
  ∃ j<n, T j=y ∧ y.tipo=2 ∧ y.vuelta=x.vuelta.otra p ∧ y.cola=x.cola

def FijaBien (A : Mundo) (x y : Nodo) :=
  Reparte A x.oferta y.oferta y.oferta ∧
  ∀ h, 0<h → h≤3 → A.salto x.cuerpo h=if h=x.cota then x.una else 0

def GiraBien (A : Mundo) (x r f y : Nodo) :=
  Reparte A x.oferta r.oferta (if x.vuelta.cierra then y.oferta else r.oferta) ∧
  ∀ h, 0<h → h≤3 → A.salto x.cuerpo h=x.vuelta.destino x.oferta f.oferta h

structure NodoBien (A : Mundo) (n : Nat) (T : Memoria) (x : Nodo) : Prop where
  fin : x.tipo=0 → x.oferta.corta=false ∧ x.cuerpo=0 ∧ x.una=0 ∧ x.dos=0
  fija : x.tipo=1 → FijaBien A x (T x.cola)
  gira : x.tipo=2 → ∃ r f, GiraA n T x r false ∧ GiraA n T x f x.vuelta.p ∧
      GiraBien A x r f (T x.cola)

variable {n i : Nat} {T : Memoria} {A : Mundo} {l : Guion} {x y : Nodo} {p : Bool}

theorem Escribe.cota (e : Escribe n T l i) : i<n := by
  cases l <;> exact e.1

theorem GiraA.anota (g : GiraA n T x y p) (e : Escribe n T l x.cola) :
    Asociacion n T (.giro (x.vuelta.otra p) l) y.oferta := by
  obtain ⟨j,hj,rfl,k,v,r⟩ := g
  exact ⟨j,⟨hj,k,v,r ▸ e⟩,rfl⟩

theorem tam_dos (d x : Nat) : zona d 2 x + 1 ≤ 4 := by
  have h := Nat.mod_lt (x >>> d) (by decide : 0<2^2)
  unfold zona
  omega

theorem anota (g : ∀ i<n, NodoBien A n T (T i)) : Fiel A (Asociacion n T) := by
  rintro l x ⟨i,u,rfl⟩
  have h := g i u.cota
  cases l with
  | fin =>
    obtain ⟨e,a,b,c⟩ := h.fin u.2
    exact .fin e a b c
  | fija c s =>
    obtain ⟨_,k,rfl,e⟩ := u
    have z := h.fija k
    exact .fija _ z.1 z.2 ⟨_,e,rfl⟩
  | giro v s =>
    obtain ⟨_,k,rfl,e⟩ := u
    obtain ⟨r,f,ha,hb,b,c⟩ := h.gira k
    exact .giro _ _ _ (tam_dos 2 _) (tam_dos 6 _) b c (ha.anota e) (hb.anota e) ⟨_,e,rfl⟩

end Particion592.Nucleo
#print axioms Particion592.Nucleo.anota
