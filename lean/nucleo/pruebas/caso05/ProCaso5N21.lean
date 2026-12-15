import LocCaso5
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg21extra : Nat := tomaNumero% "datos/P5-21.extra"
noncomputable def pg21M : Mundo := presenta baseL 21 pg21extra

private noncomputable def pg21G : Grupo := tomaGrupo% "datos/P5-21.serie"
private theorem pg21Gf0 : pg21G.t.bien pg21M.n pg21M.w := by decide +kernel
private theorem pg21Gf1 : buscar pg21M pg21G.b pg21G.mascara pg21G.t.a pg21G.d.a pg21G.a := by decide +kernel
private theorem pg21Gf2 : buscar pg21M pg21G.b pg21G.mascara pg21G.t.b pg21G.d.b pg21G.l := by decide +kernel
private theorem pg21Gf3 : buscar pg21M pg21G.b pg21G.mascara pg21G.t.c pg21G.d.c pg21G.c := by decide +kernel
private theorem pg21Gf4 : enlaza pg21M pg21G.t pg21G.d 1 pg21G.u := by decide +kernel
private theorem pg21Gf5 : enlaza pg21M pg21G.t pg21G.d 2 pg21G.v := by decide +kernel
private theorem pg21Gf6 : enlaza pg21M pg21G.t pg21G.d 3 pg21G.w := by decide +kernel
private theorem reglaspg21G : Reglas pg21M pg21G :=
  ⟨pg21Gf0,pg21Gf1,pg21Gf2,pg21Gf3,pg21Gf4,pg21Gf5,pg21Gf6⟩

private noncomputable def pg21F : Placa := tomaPlaca% "datos/P5-21.placa"
private theorem pg21Ff0 : pg21F.normal := by decide +kernel
private theorem pg21Ff1 : sinLetras pg21F.n pg21F.nodos := by decide +kernel
private theorem pg21Ff2 : pg21F.giros := by decide +kernel
private theorem pg21Ff3 : seguidas pg21F.m pg21F.nodos pg21F.cola pg21F.reforzar := by decide +kernel
private theorem pg21Ff4 : presenteEn pg21F.n pg21F.nodos pg21F.pago pg21F.acierto := by decide +kernel
private theorem pg21Ff5 : presenteEn pg21F.n pg21F.nodos pg21F.falta pg21F.fallo := by decide +kernel
private theorem pg21Ff6 : buscar pg21M pg21G.b pg21G.mascara pg21F.idiomas pg21F.destinos pg21F.busqueda := by decide +kernel
private theorem pg21Ff7 : saltos pg21M pg21F.n pg21F.nodos pg21F.falta pg21F.idiomas pg21F.destinos := by decide +kernel
private theorem pg21Ff8 : bordes pg21M.n pg21F.n pg21G.t pg21F.nodos pg21F.pago pg21F.cola := by decide +kernel
private theorem pg21Ff9 : pg21F.publica := by decide +kernel
private theorem listapg21F : Lista pg21M pg21G pg21F :=
  ⟨pg21Ff0,pg21Ff1,pg21Ff2,pg21Ff3,pg21Ff4,pg21Ff5,pg21Ff6,pg21Ff7,pg21Ff8,pg21Ff9⟩

private noncomputable def pg21T : TablaProducto := tomaProducto% "datos/P5-21.prod"
private theorem pg21Tf0 : pg21M.w=28 := by decide +kernel
private theorem pg21Tf1 : acaba pg21M.n pg21T.t := by decide +kernel
private theorem pg21Tf2 : registro pg21M.m pg21T.inicio.cant pg21T.t pg21T.inicio.datos := by decide +kernel
private theorem pg21Tf3 : indica pg21M.m pg21T.lista pg21T.inicio.control := by decide +kernel
private theorem pg21Tf4 : carga pg21M.m pg21T.lista pg21T.t pg21T.v pg21T.completar := by decide +kernel
private theorem pg21Tf5 : buscar pg21M pg21T.b pg21T.mascara pg21T.t.a pg21T.d.x pg21T.da := by decide +kernel
private theorem pg21Tf6 : buscar pg21M pg21T.b pg21T.mascara pg21T.t.b pg21T.d.y pg21T.db := by decide +kernel
private theorem pg21Tf7 : enLetra pg21M pg21T.t pg21T.d 1 pg21T.uno := by decide +kernel
private theorem pg21Tf8 : enLetra pg21M pg21T.t pg21T.d 2 pg21T.dos := by decide +kernel
private theorem pg21Tf9 : enLetra pg21M pg21T.t pg21T.d 3 pg21T.tres := by decide +kernel
private theorem pg21Tf10 : porTres pg21M pg21T.t pg21T.v pg21T.d pg21T.separador := by decide +kernel
private theorem prodpg21T : Probada pg21M pg21T :=
  ⟨pg21Tf0,pg21Tf1,pg21Tf2,pg21Tf3,pg21Tf4,pg21Tf5,pg21Tf6,pg21Tf7,pg21Tf8,pg21Tf9,pg21Tf10⟩

private noncomputable def pg21Y0 : Coleccion Testigo := tomaTestigos% "datos/P5-21-0.ped"
private theorem okpg21Y0 : pg21Y0.todas
    (Testigo.ver columnas pg21F.carta pg21T.inicio sinGiros) := by decide +kernel

private noncomputable def pg21Y1 : Coleccion Testigo := tomaTestigos% "datos/P5-21-1.ped"
private theorem okpg21Y1 : pg21Y1.todas
    (Testigo.ver columnas pg21F.carta pg21T.inicio sinGiros) := by decide +kernel

private noncomputable def pg21Y2 : Coleccion Testigo := tomaTestigos% "datos/P5-21-2.ped"
private theorem okpg21Y2 : pg21Y2.todas
    (Testigo.ver columnas pg21F.carta pg21T.inicio sinGiros) := by decide +kernel

private noncomputable def pg21Y3 : Coleccion Testigo := tomaTestigos% "datos/P5-21-3.ped"
private theorem okpg21Y3 : pg21Y3.todas
    (Testigo.ver columnas pg21F.carta pg21T.inicio sinGiros) := by decide +kernel

private noncomputable def pg21Y4 : Coleccion Testigo := tomaTestigos% "datos/P5-21-4.ped"
private theorem okpg21Y4 : pg21Y4.todas
    (Testigo.ver columnas pg21F.carta pg21T.inicio sinGiros) := by decide +kernel

noncomputable def pg21Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg21Y0) (bancoP pg21Y1)) (Coleccion.rama (bancoP pg21Y2) (Coleccion.rama (bancoP pg21Y3) (bancoP pg21Y4))))

theorem pg21Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg21M A 21) :
    Acredita (Excepcion A columnas) pg21Banco := by
  have a := listapg21F.menu reglaspg21G (M:=A) h
  have u := prodpg21T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg21Y0) (aceptaP z a u (no_gira _) okpg21Y1)) (acreditar (aceptaP z a u (no_gira _) okpg21Y2) (acreditar (aceptaP z a u (no_gira _) okpg21Y3) (aceptaP z a u (no_gira _) okpg21Y4))))

#print axioms pg21Verificado

end Particion592.Nucleo.Caso5
