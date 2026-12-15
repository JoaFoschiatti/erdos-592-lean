import LocCaso17
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso17
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg101extra : Nat := tomaNumero% "datos/P17-101.extra"
noncomputable def pg101M : Mundo := presenta baseL 101 pg101extra

private noncomputable def pg101G : Grupo := tomaGrupo% "datos/P17-101.serie"
private theorem pg101Gf0 : pg101G.t.bien pg101M.n pg101M.w := by decide +kernel
private theorem pg101Gf1 : buscar pg101M pg101G.b pg101G.mascara pg101G.t.a pg101G.d.a pg101G.a := by decide +kernel
private theorem pg101Gf2 : buscar pg101M pg101G.b pg101G.mascara pg101G.t.b pg101G.d.b pg101G.l := by decide +kernel
private theorem pg101Gf3 : buscar pg101M pg101G.b pg101G.mascara pg101G.t.c pg101G.d.c pg101G.c := by decide +kernel
private theorem pg101Gf4 : enlaza pg101M pg101G.t pg101G.d 1 pg101G.u := by decide +kernel
private theorem pg101Gf5 : enlaza pg101M pg101G.t pg101G.d 2 pg101G.v := by decide +kernel
private theorem pg101Gf6 : enlaza pg101M pg101G.t pg101G.d 3 pg101G.w := by decide +kernel
private theorem reglaspg101G : Reglas pg101M pg101G :=
  ⟨pg101Gf0,pg101Gf1,pg101Gf2,pg101Gf3,pg101Gf4,pg101Gf5,pg101Gf6⟩

private noncomputable def pg101F : Placa := tomaPlaca% "datos/P17-101.placa"
private theorem pg101Ff0 : pg101F.normal := by decide +kernel
private theorem pg101Ff1 : sinLetras pg101F.n pg101F.nodos := by decide +kernel
private theorem pg101Ff2 : pg101F.giros := by decide +kernel
private theorem pg101Ff3 : seguidas pg101F.m pg101F.nodos pg101F.cola pg101F.reforzar := by decide +kernel
private theorem pg101Ff4 : presenteEn pg101F.n pg101F.nodos pg101F.pago pg101F.acierto := by decide +kernel
private theorem pg101Ff5 : presenteEn pg101F.n pg101F.nodos pg101F.falta pg101F.fallo := by decide +kernel
private theorem pg101Ff6 : buscar pg101M pg101G.b pg101G.mascara pg101F.idiomas pg101F.destinos pg101F.busqueda := by decide +kernel
private theorem pg101Ff7 : saltos pg101M pg101F.n pg101F.nodos pg101F.falta pg101F.idiomas pg101F.destinos := by decide +kernel
private theorem pg101Ff8 : bordes pg101M.n pg101F.n pg101G.t pg101F.nodos pg101F.pago pg101F.cola := by decide +kernel
private theorem pg101Ff9 : pg101F.publica := by decide +kernel
private theorem listapg101F : Lista pg101M pg101G pg101F :=
  ⟨pg101Ff0,pg101Ff1,pg101Ff2,pg101Ff3,pg101Ff4,pg101Ff5,pg101Ff6,pg101Ff7,pg101Ff8,pg101Ff9⟩

private noncomputable def pg101T : TablaProducto := tomaProducto% "datos/P17-101.prod"
private theorem pg101Tf0 : pg101M.w=28 := by decide +kernel
private theorem pg101Tf1 : acaba pg101M.n pg101T.t := by decide +kernel
private theorem pg101Tf2 : registro pg101M.m pg101T.inicio.cant pg101T.t pg101T.inicio.datos := by decide +kernel
private theorem pg101Tf3 : indica pg101M.m pg101T.lista pg101T.inicio.control := by decide +kernel
private theorem pg101Tf4 : carga pg101M.m pg101T.lista pg101T.t pg101T.v pg101T.completar := by decide +kernel
private theorem pg101Tf5 : buscar pg101M pg101T.b pg101T.mascara pg101T.t.a pg101T.d.x pg101T.da := by decide +kernel
private theorem pg101Tf6 : buscar pg101M pg101T.b pg101T.mascara pg101T.t.b pg101T.d.y pg101T.db := by decide +kernel
private theorem pg101Tf7 : enLetra pg101M pg101T.t pg101T.d 1 pg101T.uno := by decide +kernel
private theorem pg101Tf8 : enLetra pg101M pg101T.t pg101T.d 2 pg101T.dos := by decide +kernel
private theorem pg101Tf9 : enLetra pg101M pg101T.t pg101T.d 3 pg101T.tres := by decide +kernel
private theorem pg101Tf10 : porTres pg101M pg101T.t pg101T.v pg101T.d pg101T.separador := by decide +kernel
private theorem prodpg101T : Probada pg101M pg101T :=
  ⟨pg101Tf0,pg101Tf1,pg101Tf2,pg101Tf3,pg101Tf4,pg101Tf5,pg101Tf6,pg101Tf7,pg101Tf8,pg101Tf9,pg101Tf10⟩

private noncomputable def pg101Y0 : Coleccion Testigo := tomaTestigos% "datos/P17-101-0.ped"
private theorem okpg101Y0 : pg101Y0.todas
    (Testigo.ver columnas pg101F.carta pg101T.inicio sinGiros) := by decide +kernel

private noncomputable def pg101Y1 : Coleccion Testigo := tomaTestigos% "datos/P17-101-1.ped"
private theorem okpg101Y1 : pg101Y1.todas
    (Testigo.ver columnas pg101F.carta pg101T.inicio sinGiros) := by decide +kernel

private noncomputable def pg101Y2 : Coleccion Testigo := tomaTestigos% "datos/P17-101-2.ped"
private theorem okpg101Y2 : pg101Y2.todas
    (Testigo.ver columnas pg101F.carta pg101T.inicio sinGiros) := by decide +kernel

private noncomputable def pg101Y3 : Coleccion Testigo := tomaTestigos% "datos/P17-101-3.ped"
private theorem okpg101Y3 : pg101Y3.todas
    (Testigo.ver columnas pg101F.carta pg101T.inicio sinGiros) := by decide +kernel

noncomputable def pg101Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg101Y0) (bancoP pg101Y1)) (Coleccion.rama (bancoP pg101Y2) (bancoP pg101Y3)))

theorem pg101Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg101M A 101) :
    Acredita (Excepcion A columnas) pg101Banco := by
  have a := listapg101F.menu reglaspg101G (M:=A) h
  have u := prodpg101T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg101Y0) (aceptaP z a u (no_gira _) okpg101Y1)) (acreditar (aceptaP z a u (no_gira _) okpg101Y2) (aceptaP z a u (no_gira _) okpg101Y3)))

#print axioms pg101Verificado

end Particion592.Nucleo.Caso17
