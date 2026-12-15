import TernasK
import TransponerK

/-!
# Exportar filas iniciales de una tabla ya verificada

En la representación compacta cada predicado ocupa 32 bits. Solo se
exporta el prefijo de la tabla que se usa en las cláusulas.
-/
namespace Particion592.Nucleo
variable {A : Mundo} {i j n x z : Nat} {t p : Terna}

def campo (x i : Nat) := (x >>> (32*i)) &&& ((1 <<< 32)-1)

theorem campo_eq (x i : Nat) : campo x i=zona (32*i) 32 x := by
  rw [campo,zona,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]

def empaquetaFilas (m k x : Nat) :=
  corte 1 (32*k) (volcar m 5 x)

theorem del_prefijo {m k : Nat} (ord : ordenado m 5) (hk : k≤tam m)
    (hi : i<k) (h : empaquetaFilas m k x=z) :
    campo z i = fila (tam m) i x % 2^32 := by
  have u := leer_volcado ord (Nat.lt_of_lt_of_le hi hk) x
  change zona (32*i) 32 _ = fila _ i x % 2^32 at u
  rw [campo_eq,← h,← u]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [zona,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    empaquetaFilas,corte,llenas,Nat.testBit_and,Nat.one_shiftLeft,Nat.one_mul,
    Nat.testBit_two_pow_sub_one]
  by_cases h : j<32
  · simp [h,show 32*i+j<32*k by omega]
  simp [h]

def Serie (A : Mundo) (k : Nat) (p : Terna) :=
  ∀ i<k, Union A (campo p.a i) (campo p.b i) (campo p.c i)

def exporta (A : Mundo) (k : Nat) (t p : Terna) :=
  ordenado A.m 5 && k ≤ A.n &&
  corte A.n 32 t.a == t.a && corte A.n 32 t.b == t.b && corte A.n 32 t.c == t.c &&
  empaquetaFilas A.m k t.a == p.a && empaquetaFilas A.m k t.b == p.b &&
  empaquetaFilas A.m k t.c == p.c

theorem exportado {k : Nat} (h : Correctas A t) (e : exporta A k t p) :
    Serie A k p := by
  intro i hi
  simp only [exporta,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨ord,hk⟩,a⟩,b⟩,c⟩,ha⟩,hb⟩,hc⟩ := e
  have q := Nat.lt_of_lt_of_le hi hk
  have corto (x : Nat) (u : corte A.n 32 x=x) :
      fila (tam A.m) i x%2^32=fila A.n i x :=
    Nat.mod_eq_of_lt (ancho_columna q u)
  rw [del_prefijo ord hk hi ha,del_prefijo ord hk hi hb,del_prefijo ord hk hi hc,
    corto _ a,corto _ b,corto _ c]
  exact h _ q

def enlaza (A : Mundo) (t d : Terna) (x : Nat) (r : Red) :=
  contiene A.n (3*A.w) (t.unir A.n A.w) ((Terna.sig A t d x).unir A.n A.w) r

theorem comprobadas {k b mascara : Nat} {d : Terna}
    (ra rb rc ru rv rw : Red)
    (h : t.bien A.n A.w)
    (a : buscar A b mascara t.a d.a ra)
    (l : buscar A b mascara t.b d.b rb)
    (c : buscar A b mascara t.c d.c rc)
    (u : enlaza A t d 1 ru)
    (v : enlaza A t d 2 rv)
    (w : enlaza A t d 3 rw)
    (e : exporta A k t p) : Serie A k p := by
  apply exportado _ e
  have act (x : Nat) (r : Red) (f : enlaza A t d x r) : Continua A t x :=
    sucesores h (buscado a) (buscado l) (buscado c) (contiene_bien f)
  exact validar h (act 1 _ u) (act 2 _ v) (act 3 _ w)

end Particion592.Nucleo
#print axioms Particion592.Nucleo.comprobadas
