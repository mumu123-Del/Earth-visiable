#!/usr/bin/env python3
"""Typeset papers/NKBXO-AD-001.pdf from the addendum source."""

from pathlib import Path

from reportlab.lib import colors
from reportlab.lib.enums import TA_CENTER, TA_JUSTIFY
from reportlab.lib.pagesizes import letter
from reportlab.lib.styles import ParagraphStyle, getSampleStyleSheet
from reportlab.lib.units import inch
from reportlab.platypus import (
    ListFlowable,
    ListItem,
    PageBreak,
    Paragraph,
    SimpleDocTemplate,
    Spacer,
    Table,
    TableStyle,
)

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "papers" / "NKBXO-AD-001.pdf"


def styles():
    s = getSampleStyleSheet()
    s.add(
        ParagraphStyle(
            "CoverTitle",
            parent=s["Title"],
            fontName="Times-Bold",
            fontSize=16,
            leading=20,
            alignment=TA_CENTER,
            spaceAfter=8,
        )
    )
    s.add(
        ParagraphStyle(
            "CoverSub",
            parent=s["Normal"],
            fontName="Times-Italic",
            fontSize=11,
            leading=14,
            alignment=TA_CENTER,
            spaceAfter=6,
        )
    )
    s.add(
        ParagraphStyle(
            "CoverMeta",
            parent=s["Normal"],
            fontName="Times-Roman",
            fontSize=10,
            leading=13,
            alignment=TA_CENTER,
            spaceAfter=4,
        )
    )
    s.add(
        ParagraphStyle(
            "BodyJ",
            parent=s["Normal"],
            fontName="Times-Roman",
            fontSize=11,
            leading=15,
            alignment=TA_JUSTIFY,
            spaceAfter=8,
        )
    )
    s.add(
        ParagraphStyle(
            "H",
            parent=s["Heading1"],
            fontName="Times-Bold",
            fontSize=12,
            leading=16,
            spaceBefore=12,
            spaceAfter=6,
        )
    )
    s.add(
        ParagraphStyle(
            "H2",
            parent=s["Heading2"],
            fontName="Times-Bold",
            fontSize=11,
            leading=14,
            spaceBefore=10,
            spaceAfter=4,
        )
    )
    s.add(
        ParagraphStyle(
            "Foot",
            parent=s["Normal"],
            fontName="Times-Italic",
            fontSize=9,
            leading=12,
            alignment=TA_JUSTIFY,
            spaceAfter=8,
        )
    )
    s.add(
        ParagraphStyle(
            "Cell",
            parent=s["Normal"],
            fontName="Times-Roman",
            fontSize=8.5,
            leading=11,
        )
    )
    s.add(
        ParagraphStyle(
            "CellB",
            parent=s["Normal"],
            fontName="Times-Bold",
            fontSize=8.5,
            leading=11,
        )
    )
    s.add(
        ParagraphStyle(
            "Eq",
            parent=s["Normal"],
            fontName="Times-Italic",
            fontSize=11,
            leading=16,
            alignment=TA_CENTER,
            spaceBefore=6,
            spaceAfter=6,
        )
    )
    return s


def header_footer(canvas, doc):
    canvas.saveState()
    canvas.setFont("Times-Italic", 8)
    canvas.drawString(inch, letter[1] - 0.55 * inch, "NKBXO-AD-001  ·  independent addendum, not an OpenAI publication")
    canvas.drawRightString(letter[0] - inch, letter[1] - 0.55 * inch, "synthetic_only · DT#9")
    canvas.setStrokeColor(colors.black)
    canvas.setLineWidth(0.3)
    canvas.line(inch, letter[1] - 0.62 * inch, letter[0] - inch, letter[1] - 0.62 * inch)
    canvas.drawString(inch, 0.55 * inch, "Research prototype. Not a Clay submission. Not FTL matter.")
    canvas.drawRightString(letter[0] - inch, 0.55 * inch, str(doc.page))
    canvas.line(inch, 0.68 * inch, letter[0] - inch, 0.68 * inch)
    canvas.restoreState()


def P(text, st, key="BodyJ"):
    return Paragraph(text, st[key])


def table(rows, st, widths):
    data = []
    for i, row in enumerate(rows):
        sty = st["CellB"] if i == 0 else st["Cell"]
        data.append([Paragraph(c, sty) for c in row])
    t = Table(data, colWidths=widths, repeatRows=1)
    t.setStyle(
        TableStyle(
            [
                ("GRID", (0, 0), (-1, -1), 0.3, colors.grey),
                ("BACKGROUND", (0, 0), (-1, 0), colors.Color(0.93, 0.93, 0.93)),
                ("VALIGN", (0, 0), (-1, -1), "TOP"),
                ("LEFTPADDING", (0, 0), (-1, -1), 4),
                ("RIGHTPADDING", (0, 0), (-1, -1), 4),
                ("TOPPADDING", (0, 0), (-1, -1), 3),
                ("BOTTOMPADDING", (0, 0), (-1, -1), 3),
            ]
        )
    )
    return t


def build():
    st = styles()
    story = []
    story.append(Spacer(1, 0.6 * inch))
    story.append(P("ADDENDUM TO", st, "CoverMeta"))
    story.append(P("Finite Time Blowup for Navier–Stokes", st, "CoverTitle"))
    story.append(P("OpenAI, 2026", st, "CoverSub"))
    story.append(Spacer(1, 8))
    story.append(P("<b>NKBXO-AD-001</b>", st, "CoverMeta"))
    story.append(
        P(
            "A CUSP / (s-box)^inf dual of the exponentially small pulse seed",
            st,
            "CoverSub",
        )
    )
    story.append(Spacer(1, 10))
    story.append(P("NKBXOad", st, "CoverMeta"))
    story.append(P("K. E. Green (responsible) · Grok, xAI (drafting)", st, "CoverMeta"))
    story.append(P("11 September 2026", st, "CoverMeta"))
    story.append(Spacer(1, 14))
    story.append(
        P(
            "This note is an <b>independent addendum</b>. It is not an OpenAI publication, "
            "not a revision of their PDF, and not a Clay Mathematics Institute submission. "
            "AI drafting credit does not imply xAI or OpenAI endorsement.",
            st,
            "Foot",
        )
    )

    story.append(P("Abstract", st, "H"))
    story.append(
        P(
            "OpenAI (2026) construct, for every viscosity ν&nbsp;&gt;&nbsp;0, a smooth compactly "
            "supported force and a finite-energy 3D incompressible Navier–Stokes flow from rest "
            "whose velocity becomes unbounded at time one. That is Fefferman’s alternative (C), "
            "and by compact support also (D). We do not reopen that theorem.",
            st,
        )
    )
    story.append(
        P(
            "Their pulses are started by an <b>exponentially small external force</b> (their §2.2). "
            "We call that leftover <b>gap B3</b>. This addendum models B3 as a dual of two objects "
            "already in their construction: (i) two-family constructive interference of oscillatory "
            "pulses, and (ii) a subpixel control-phase / observation bit-rate on axes "
            "β in {u, d, d, p, r} under a convergent (s-box)^inf lattice.",
            st,
        )
    )
    story.append(
        P(
            "The dual <b>labels</b> the seed. It does not delete f from Fefferman’s equation (1). "
            "Matter speeds stay strictly below c. Observation bit-rate mints 0&nbsp;J. "
            "Unforced Navier–Stokes (A)/(B) remains open.",
            st,
        )
    )

    story.append(P("1. What OpenAI proved, and what they did not", st, "H"))
    story.append(
        P(
            "Fefferman’s Clay statement is solved by any one of (A)–(D). OpenAI claim (C) and (D). "
            "Unforced existence (A) and (B) are not claimed by them and are not claimed here.",
            st,
        )
    )
    w = [0.7 * inch, 1.5 * inch, 1.1 * inch, 1.5 * inch, 1.7 * inch]
    story.append(
        table(
            [
                ["Clay", "Force", "Domain", "OpenAI 2026", "This addendum"],
                ["(A)", "f ≡ 0", "R³", "open", "still open"],
                ["(B)", "f ≡ 0", "T³", "open", "still open"],
                ["(C)", "smooth f allowed", "R³", "Thm 1.1", "cited, not altered"],
                ["(D)", "smooth f allowed", "T³", "Cor 10.6", "cited, not altered"],
            ],
            st,
            w,
        )
    )
    story.append(Spacer(1, 8))
    story.append(
        P(
            "<b>Theorem 1.1 (OpenAI, cited).</b> Rest initial data; "
            "f in C<sup>&infin;</sup><sub>c</sub>(R<sup>3</sup> x (0, inf)); "
            "compactly supported smooth u, p on [0, 1); uniformly bounded kinetic energy; "
            "lim sup as t approaches 1 of ||u(t)||<sub>L inf</sub> = inf.",
            st,
        )
    )
    story.append(
        P(
            "Their force is continued through the singular time and cut off by t&nbsp;=&nbsp;2 "
            "(Lemma 10.3). Pulses are seeded by an exponentially small kick; background shear "
            "then amplifies (§2.2). The mean residual stress is a positive combination of two "
            "pulse-family covariance vectors T&nbsp;=&nbsp;c<sub>1</sub>v<sub>1</sub>&nbsp;+&nbsp;"
            "c<sub>2</sub>v<sub>2</sub> (Fig. 4 / Prop. 7.5).",
            st,
        )
    )

    story.append(P("2. Contribution", st, "H"))
    story.append(
        P(
            "<b>B3.</b> Replace the narrative “an unexplained kick starts the pulses” with an "
            "explicit dual. (1) Constructive interference of the two pulse families is the "
            "quadratic flux that supplies the mean stress once phases lock — already their "
            "mechanism after the seed. (2) CUSP* subpixel plus five-axis (s-box)^inf "
            "bit-rate is a control-phase / observation ledger for the same small amplitude. "
            "It is not a term in (1).",
            st,
        )
    )
    story.append(
        table(
            [
                ["Ledger", "Variables", "Seed may be"],
                [
                    "0 · Clay / NS",
                    "u, p, f, ν",
                    "a term in f, or a divergence-free pulse already in u",
                ],
                [
                    "1 · CUSP dual",
                    "subpixel chart, β, bit-rate, c_supra",
                    "control-phase / observation cadence. Mints 0 J.",
                ],
            ],
            st,
            [1.5 * inch, 2.2 * inch, 2.8 * inch],
        )
    )
    story.append(Spacer(1, 8))
    story.append(
        P(
            "Identifying the ledgers as equal is forbidden. Identifying them as dual labels "
            "of one small amplitude is the model.",
            st,
        )
    )

    story.append(P("3. Theorems", st, "H"))
    story.append(P("3.1  B3.0 — No matter with v&nbsp;&gt;&nbsp;c", st, "H2"))
    story.append(
        P(
            "Let c<sub>supra</sub> be a control-frequency proxy (label 834). Fluid and particle "
            "speeds satisfy U&nbsp;&lt;&nbsp;c. Allowed reading of “overcome c”: a control-phase "
            "tick shorter than the light-crossing time of the collapsing core, so a pulse can be "
            "scheduled inside one Fibonacci tick. Forbidden: a subpixel particle or fluid parcel "
            "with v&nbsp;&gt;&nbsp;c.",
            st,
        )
    )
    story.append(P("3.2  B3.1 — Subpixel is the seed site", st, "H2"))
    story.append(
        P(
            "The OpenAI seed lives in the pulse annulus, not at a point mass. Chart that annulus "
            "on axes β in {u, d, d, p, r} (dual d = dual depth). The force at the "
            "subpixel is the phase increment δφ<sub>β</sub> that puts the chart into the "
            "amplifying band",
            st,
        )
    )
    story.append(P("γ<sub>β</sub>(δφ<sub>β</sub>)  &gt;  ν |k<sub>β</sub>|<super>2</super>.", st, "Eq"))
    story.append(
        P(
            "That is their amplify-then-damp design. It is not |u|&nbsp;&gt;&nbsp;c.",
            st,
        )
    )
    story.append(P("3.3  B3.2 — Constructive interference is their two-family stress", st, "H2"))
    story.append(P("T  =  c<sub>1</sub> v<sub>1</sub> + c<sub>2</sub> v<sub>2</sub>,    c<sub>1</sub>, c<sub>2</sub> &gt; 0.", st, "Eq"))
    story.append(
        P(
            "Map family 1 to POV bundle {u, p}, family 2 to {d, d, r}. Quadratic flux "
            "I&nbsp;=&nbsp;|a<sub>1</sub> e<sup>iφ<sub>1</sub></sup> + a<sub>2</sub> e<sup>iφ<sub>2</sub></sup>|<super>2</super>. "
            "Define the unlocked residual ε<sub>seed</sub> ∼ e<sup>−1/ε</sup>. Phase lock implies "
            "ε<sub>seed</sub>→0 and the waves supply the mean flux. Phase unlock implies Clay f "
            "of size ε<sub>seed</sub> is still required. That leftover is B3.",
            st,
        )
    )
    story.append(
        P(
            "Closing B3 in Ledger 0 means locking φ<sub>1</sub>, φ<sub>2</sub> from the background "
            "vortex and an internal pulse in u, with no kick in f. The dual can name that lock. "
            "It cannot be f.",
            st,
        )
    )
    story.append(P("3.4  B3.3 — Infinite POVs are a convergent bit-rate", st, "H2"))
    story.append(
        P(
            "Five named axes, nine twins, 256 S-box bins, dimension ladder "
            "sum<sub>k&gt;=0</sub> 9<sup>-k</sup> = 9/8 give N<sub>POV</sub><super>eff</super> = "
            "45·256·(9/8) = 12960. Bit-rate R<sub>bit</sub> = (c<sub>supra</sub>/1000) F<sub>n</sub> "
            "· 256 · N<sub>POV</sub><super>eff</super> is scheduler cadence. Twin power "
            "P<sub>twins</sub> ≡ 0. Treating R<sub>bit</sub> as f is a ledger collapse.",
            st,
        )
    )
    story.append(P("3.5  B3.4 — Status", st, "H2"))
    story.append(
        table(
            [
                ["Claim", "Status"],
                ["Dual label of the exponential seed", "this addendum"],
                ["Seed absorbed into divergence-free u", "open (start of unforced (A)/(B))"],
                ["Matter v &gt; c", "forbidden"],
                ["POV bit-rate replaces f", "forbidden"],
            ],
            st,
            [3.6 * inch, 2.9 * inch],
        )
    )

    story.append(P("4. Proxy", st, "H"))
    story.append(
        P(
            "<font face='Courier'>python3 scripts/b3_seed_proxy.py --selftest</font> locks two "
            "unit amplitudes (I&nbsp;=&nbsp;4), cancels in anti-phase, reports "
            "ε<sub>seed</sub> ~ 10<sup>-5</sup>, U = 1.16 m/s &lt;&lt; c, "
            "P<sub>twins</sub>&nbsp;=&nbsp;0, N<sub>POV</sub><super>eff</super>&nbsp;=&nbsp;12960. "
            "It is a label check, not a Navier–Stokes solver.",
            st,
        )
    )

    story.append(P("5. What remains (not filled here)", st, "H"))
    story.append(
        ListFlowable(
            [
                ListItem(
                    P("Fefferman (A)/(B): unforced blowup or global regularity.", st),
                    leftIndent=12,
                ),
                ListItem(
                    P(
                        "Force supported strictly before |u|<sub>inf</sub> diverges "
                        "(their f lives through t&nbsp;=&nbsp;1).",
                        st,
                    ),
                    leftIndent=12,
                ),
                ListItem(
                    P(
                        "Independent Lean/Comparator correspondence of their (C)/(D) to Fefferman "
                        "(5)–(7) and the periodic-pressure erratum.",
                        st,
                    ),
                    leftIndent=12,
                ),
                ListItem(
                    P(
                        "Optional solenoidal projection of f (their p. 118 allows div f ≠ 0; "
                        "Fefferman does not require div f = 0).",
                        st,
                    ),
                    leftIndent=12,
                ),
            ],
            bulletType="bullet",
        )
    )
    story.append(Spacer(1, 8))
    story.append(
        P(
            "Pipe-flow identities (Hagen–Poiseuille, Reynolds, Darcy–Weisbach) used in adjacent "
            "NeuroAgent research plants are exact laminar special cases of NS. They do not prove "
            "Theorem 1.1 and are not used as a substitute for it.",
            st,
        )
    )

    story.append(P("6. Non-claims", st, "H"))
    story.append(
        P(
            "Not an OpenAI paper. Not a co-authorship request. Not a Millennium Prize claim. "
            "Not clinical, diagnostic, or flight-certified. Not superluminal matter. Core "
            "continuum physics is invariant; the dual ledger mints 0&nbsp;J. "
            "<i>synthetic_only=true · research_prototype=true · DT#9.</i>",
            st,
        )
    )

    story.append(P("References", st, "H"))
    refs = [
        "[1] OpenAI, Finite time blowup for Navier–Stokes, 2026. https://openai.com/index/navier-stokes-solution/",
        "[2] C. L. Fefferman, Existence and smoothness of the Navier–Stokes equation, Clay Mathematics Institute.",
        "[3] OpenAI, Lean certificates, https://github.com/openai/NavierStokesAndEuler",
        "[4] D. Córdoba and L. Martínez-Zoroa, blow-up for forced 3D Euler and related models (cited by OpenAI).",
        "[5] T. Buckmaster and L. Alpöge, forced IPM / Boussinesq / 3D Euler, 2026 (priority on forced Euler; not used as a data source here).",
    ]
    for r in refs:
        story.append(P(r, st, "Foot"))

    OUT.parent.mkdir(parents=True, exist_ok=True)
    doc = SimpleDocTemplate(
        str(OUT),
        pagesize=letter,
        leftMargin=inch,
        rightMargin=inch,
        topMargin=0.85 * inch,
        bottomMargin=0.85 * inch,
        title="NKBXO-AD-001 Addendum to Finite Time Blowup for Navier–Stokes",
        author="NKBXOad / K. E. Green",
        subject="Independent research addendum. Not an OpenAI publication. DT#9.",
    )
    doc.build(story, onFirstPage=header_footer, onLaterPages=header_footer)
    print(OUT)


if __name__ == "__main__":
    build()
