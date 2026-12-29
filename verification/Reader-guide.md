# Which protocol should a reader use?

For the 112-site demonstration in Section 10 of *Wiring and diagnostic information in adaptive endpoint search*.

A diagnostic unit knows which of the 41 first-stage connections are unavailable. The reader knows the protocol, receives one message and can read the register. The first OR is mandatory and costs one response, even when ignored. All later readings are accurate. A failure can prevent an alarm from contributing to the initial OR. The same site can still be detected by the ordinary scans.

## One experiment to start with

For the optimal protocol, open **TwoBits.html**. Select Hidden endpoints, then Interior hit. The report stays 11. Site 84 changes the first result, and the reader still returns 81 and 104. The encoder and reader are in two_bits.py.

For the earlier restricted comparison open **Advice.html**. Pick **Hidden endpoints**. Both extreme alarms are on sites whose first connections failed. Pick **Interior hit**. The endpoints remain 1 and 110. The extra alarm on site 8 changes the first answer. Expand **Inspect scans** to see what the reader did with the same diagnostic message. The diagnostic unit does not observe the alarms when it chooses the message.

| Hard limit | What to send | Worst case |
|---|---|---|
| 13 readings | Add dummy failures if needed and encode the resulting six failed contacts by their index | 23 bits, exact minimum |
| 14 readings | Send the index of the first graph containing no fully failed edge | 2 bits, exact minimum |
| 15 readings | Send nothing. Ignore the gate and locate each endpoint by bisection | 0 bits, exact minimum |

The rate counts fixed-length messages. The 13-reading controller handles 4,496,388 failure patterns of size six using two tree templates. No list of millions of trees is required.

## The optimal four reports

An edge in the selected graph certifies that at least one of its two sites is live. All edges of the row give simultaneous guarantees. On a miss none of those pairs can be the endpoints. The words 00, 01, 10 and 11 remove 25, 30, 45 and 45 pairs respectively. Use the corresponding miss tree or the common hit tree. See Exact.md.

## The older three-bit group promises in Advice.html

| Word | Promise |
|---|---|
| 000 | Contacts 1–3 all work |
| 001 | Contacts 4–6 all work |
| 010 | Contacts 7–9 all work |
| 011 | At most one failure among 96–105 |
| 100 | At most one failure among 81–95 and 106–112 taken together |

The encoder tries 011 and 100 first. If both fail, at least four failures are on the right, leaving at most two failures among the three left triples. On a miss an intact triple can be discarded. A group with one possible failure still allows a single alarm inside it, so its whole range cannot be discarded. The special tree excludes only two distinct endpoints in that group. Try failures 81, 82, 96, 97, 1 and 4. The only valid word is 010. Adding failure 7 would block all five promises.

The earlier seven-triple scheme also cost three bits. The new scheme frees two codewords and leaves three binary patterns unused. It does not reduce the bit count for a single fixed-length message. If the data link can batch 100 independent reports, enumerating all 100-symbol strings needs 233 bits for this alphabet and 281 bits for seven symbols. The batching comparison assumes no latency limit between messages. It says nothing about energy consumption.

## A rule when reads and communication have different prices

Let λ be the price of a fixed diagnostic bit in units of one binary response. Assume nonnegative prices and omit local processing, framing and physical wiring costs. The three optimal costs at fixed deadlines are 13 + 23λ, 14 + 2λ and 15. The lower envelope is exact for this inventory.

| Price | Optimal deadline |
|---|---|
| 0 to 1/21 | 13 |
| 1/21 to 1/2 | 14 |
| At least 1/2 | 15 |

Both adjacent budgets are optimal at a shared endpoint. The construction avoids the earlier three-bit group restriction. These are model costs. Actual implementation time and energy require measurements.

The information bound rules out fewer than 13 readings on this bank. More than 15 cannot reduce this price because the 15-reading solution already uses zero bits. For equal bit and reading costs, the fastest deadline uses 36 charged units and the zero-message protocol uses 15. If diagnostics matter chiefly because the gate must report by a tight deadline, a hard feasibility constraint can override the price calculation.

This is a model-based design rule. A physical system must account for the actual communications channel, timing and cost of the scan network.


The alternative in Bank29.md and bank29.py uses 29 installed contacts and five reports at 14 reads. The calculations above use the original 41-contact bank.
