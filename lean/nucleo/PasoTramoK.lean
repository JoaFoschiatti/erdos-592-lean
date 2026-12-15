import JuntasK

/-!
# Comprobar en paralelo las transiciones de un tramo

En un destino cuyo idioma del segmento es el vacío no hay que
continuar. En las demás filas se exige un sucesor en la misma tabla.
-/
namespace Particion592.Nucleo
variable {A : Mundo} {n i j m a b q h : Nat} {t s : Terna} {r : Red} {c : Control}

structure ParEtiquetas where
  x : Nat
  y : Nat

def propuesta (A : Mundo) (t : Terna) (p : ParEtiquetas) (h : Nat) : Terna :=
  ⟨destino A t.a p.x h,destino A t.b p.y h,t.c⟩

def enLetra (A : Mundo) (t : Terna) (p : ParEtiquetas) (h : Nat) (r : Red) :=
  let u := propuesta A t p h
  cabeEn A.n t (condicion A.n (alguno A.n u.a 28) u t) r

variable {p d : ParEtiquetas}

theorem cabe_destino (w : A.w=28) (hi : i<A.n) (t : Asociado A a b) (h : Nat) :
    fila A.n i (destino A a b h) < 2^28 := by
  rw [leer_destino t hi]
  have u := ancho_salto (A:=A) (by omega) (fila A.n i a) h
  rwa [w] at u

theorem en_letra (w : A.w=28) (pt : pequena A.n t)
    (u : Asociado A t.a p.x) (v : Asociado A t.b p.y) (hi : i<A.n)
    (e : enLetra A t p h r) (no : A.salto (fila A.n i t.a) h≠0) :
    Ubica A.n t (A.salto (fila A.n i t.a) h) (A.salto (fila A.n i t.b) h) (fila A.n i t.c) := by
  have c := cabe_destino w hi u h
  have x := (algo hi c).mpr ((leer_destino u hi h).symm ▸ no)
  have z : TresCotas A.n i (propuesta A t p h) :=
    ⟨c,cabe_destino w hi v h,(pequena_bien pt hi).c⟩
  have y := cabe_condicion e pt hi z x
  simpa only [propuesta,leer_destino u hi,leer_destino v hi] using y

def listado (m : Nat) (d : ParEtiquetas) : Terna := ⟨indices m,d.x,d.y⟩

def indica (m : Nat) (d : ParEtiquetas) (c : Control) :=
  pequena (tam m) (listado m d) && ordenado m 5 && c.cuenta ≤ tam m &&
  empaquetaFilas m c.cuenta d.x == c.pred && empaquetaFilas m c.cuenta d.y == c.sig

def carga (m : Nat) (d : ParEtiquetas) (t s : Terna) (r : Red) :=
  pequena (tam m) s && t.c == s.a && cabeEn (tam m) (listado m d) s r

theorem salida (e : indica m d c) (g : carga m d t s r)
    (hi : i<tam m) (u : fila (tam m) i t.c<c.cuenta) :
    fila (tam m) i s.b = campo c.pred (fila (tam m) i t.c) ∧
    fila (tam m) i s.c = campo c.sig (fila (tam m) i t.c) := by
  simp only [indica,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  obtain ⟨⟨⟨⟨hd,ord⟩,le⟩,h1⟩,h2⟩ := e
  simp only [carga,Bool.and_eq_true,beq_iff_eq] at g
  obtain ⟨⟨ps,f⟩,k⟩ := g
  obtain ⟨j,hj,a,b,q⟩ := cabe_en k hd hi (pequena_bien ps hi)
  rw [listado,leer_indices hj,← f] at a
  subst j
  have v := pequena_bien hd hj
  have aux (x : Nat) (h : x<2^28) : x % 2^32=x :=
    Nat.mod_eq_of_lt (Nat.lt_trans h (by decide : 2^28<2^32))
  rw [del_prefijo ord le u h1,del_prefijo ord le u h2]
  exact ⟨b.symm.trans (aux _ v.b).symm,q.symm.trans (aux _ v.c).symm⟩

def acaba (n : Nat) (t : Terna) := si n (t.a &&& neg n (alguno n t.c 28)) t.b

theorem acaba_bien (pt : pequena n t) (hi : i<n) (e : acaba n t)
    (fin : (fila n i t.a).testBit 0) (cero : fila n i t.c=0) :
    (fila n i t.b).testBit 0 := by
  rw [un_digito hi] at *
  apply lee_si hi e
  simp [lee_neg hi,fin]
  exact (Bool.not_eq_true _).mp (fun q => ((algo hi (pequena_bien pt hi).c).mp q) cero)

def porTres (A : Mundo) (t s : Terna) (p : ParEtiquetas) (r : Red) :=
  let g := t.a &&& alguno A.n t.c 28
  let y : Terna := ⟨s.b,destino A t.b p.y 3,s.c⟩
  cabeEn A.n t (condicion A.n g y t) r

theorem con_tres (w : A.w=28) (pt : pequena A.n t) (ps : pequena A.n s)
    (hi : i<A.n) (v : Asociado A t.b p.y)
    (g : porTres A t s p r) (fin : (fila A.n i t.a).testBit 0) (no : 0<fila A.n i t.c) :
    Ubica A.n t (fila A.n i s.b) (A.salto (fila A.n i t.b) 3) (fila A.n i s.c) := by
  let y : Terna := ⟨s.b,destino A t.b p.y 3,s.c⟩
  have py : TresCotas A.n i y :=
    ⟨(pequena_bien ps hi).b,cabe_destino w hi v 3,(pequena_bien ps hi).c⟩
  have a : (t.a &&& alguno A.n t.c 28).testBit i := by
    rw [un_digito hi] at fin
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨fin,(algo hi (pequena_bien pt hi).c).mpr (by omega)⟩
  simpa only [y,leer_destino v hi] using cabe_condicion g pt hi py a

end Particion592.Nucleo
#print axioms Particion592.Nucleo.salida
#print axioms Particion592.Nucleo.con_tres
